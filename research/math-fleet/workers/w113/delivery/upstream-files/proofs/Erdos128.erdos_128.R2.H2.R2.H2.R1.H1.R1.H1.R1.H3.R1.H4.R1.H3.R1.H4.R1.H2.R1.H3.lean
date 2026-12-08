import OMAReductions.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H4_R1_H2_R1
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
def t1213 := AffineClosure.positive t1212 l1212
def l1213 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,1,-1]
def t2139 := AffineClosure.negative t1213 l1213
def l2139 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,-1,1]
def t2383 := AffineClosure.negative t2139 l2139
def l2383 : Linear 13 := ![-1,1,1,1,1,1,-1,-1,1,-1,-1,-1,1]
def t2384 := AffineClosure.positive t2383 l2383
def l2384 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,-1,1]
def t2408 := AffineClosure.negative t2384 l2384
def l2408 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,1]
def t2514 := AffineClosure.negative t2408 l2408
def l2514 : Linear 13 := ![1,-1,1,1,-1,1,-1,1,-1,1,-1,-1,1]
def t2688 := AffineClosure.negative t2514 l2514
def l2688 : Linear 13 := ![1,1,-1,-1,-1,-1,-1,1,1,-1,1,1,-1]
def t2689 := AffineClosure.positive t2688 l2688
def l2689 : Linear 13 := ![1,1,1,1,-1,-1,-1,-1,1,1,1,1,-1]
def t2690 := AffineClosure.positive t2689 l2689
def l2690 : Linear 13 := ![-1,1,-1,1,-1,1,-1,-1,1,-1,1,1,-1]
def t2691 := AffineClosure.positive t2690 l2690
def l2691 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,1,1]
def t2692 := AffineClosure.positive t2691 l2691
def l2692 : Linear 13 := ![1,-1,-1,1,1,-1,1,1,-1,1,-1,1,1]
def t2693 := AffineClosure.positive t2692 l2692
def l2693 : Linear 13 := ![1,-1,1,1,-1,-1,1,-1,1,-1,1,1,-1]
def t2694 := AffineClosure.positive t2693 l2693
def t2695 := AffineClosure.negative t2693 l2693
def l2695 : Linear 13 := ![-1,-1,1,-1,1,1,-1,-1,1,1,-1,-1,1]
def t2696 := AffineClosure.positive t2695 l2695
def t2697 := AffineClosure.negative t2695 l2695
def t2698 := AffineClosure.negative t2692 l2692
def l2698 : Linear 13 := ![1,1,1,-1,-1,-1,1,1,-1,-1,1,1,-1]
def t2699 := AffineClosure.positive t2698 l2698
def l2699 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t2700 := AffineClosure.positive t2699 l2699
def t2701 := AffineClosure.negative t2699 l2699
def t2702 := AffineClosure.negative t2698 l2698
def t2703 := AffineClosure.negative t2691 l2691
def t2704 := AffineClosure.negative t2690 l2690
def l2704 : Linear 13 := ![-1,-1,-1,1,1,1,1,-1,1,1,-1,-1,1]
def t2705 := AffineClosure.positive t2704 l2704
def l2705 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t2706 := AffineClosure.positive t2705 l2705
def l2706 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,-1,1]
def t2707 := AffineClosure.positive t2706 l2706
def l2707 : Linear 13 := ![1,1,1,-1,-1,-1,1,1,-1,-1,1,-1,-1]
def t2708 := AffineClosure.positive t2707 l2707
def t2709 := AffineClosure.negative t2707 l2707
def t2710 := AffineClosure.negative t2706 l2706
def l2710 : Linear 13 := ![1,1,1,-1,1,-1,1,-1,-1,1,-1,1,-1]
def t2711 := AffineClosure.positive t2710 l2710
def t2712 := AffineClosure.negative t2710 l2710
def t2713 := AffineClosure.negative t2705 l2705
def l2713 : Linear 13 := ![1,1,-1,-1,-1,-1,-1,1,-1,1,1,1,1]
def t2714 := AffineClosure.positive t2713 l2713
def l2714 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,-1]
def t2715 := AffineClosure.positive t2714 l2714
def t2716 := AffineClosure.negative t2714 l2714
def l2716 : Linear 13 := ![1,1,-1,-1,-1,-1,1,1,-1,1,1,-1,-1]
def t2717 := AffineClosure.positive t2716 l2716
def t2718 := AffineClosure.negative t2716 l2716
def t2719 := AffineClosure.negative t2713 l2713
def l2719 : Linear 13 := ![1,-1,-1,1,1,-1,1,1,-1,1,-1,1,1]
def t2720 := AffineClosure.positive t2719 l2719
def t2721 := AffineClosure.negative t2719 l2719
def t2722 := AffineClosure.negative t2704 l2704
def t2723 := AffineClosure.negative t2689 l2689
def l2723 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,-1,1]
def t2724 := AffineClosure.positive t2723 l2723
def l2724 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,1]
def t2725 := AffineClosure.positive t2724 l2724
def l2725 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t2726 := AffineClosure.positive t2725 l2725
def t2727 := AffineClosure.negative t2725 l2725
def t2728 := AffineClosure.negative t2724 l2724
def t2729 := AffineClosure.negative t2723 l2723
def l2729 : Linear 13 := ![1,1,1,-1,-1,-1,1,1,-1,-1,1,-1,-1]
def t2730 := AffineClosure.positive t2729 l2729
def t2731 := AffineClosure.negative t2729 l2729
def l2731 : Linear 13 := ![-1,-1,1,-1,1,1,1,-1,1,1,-1,-1,-1]
def t2732 := AffineClosure.positive t2731 l2731
def l2732 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,1,-1]
def t2733 := AffineClosure.positive t2732 l2732
def l2733 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,1,-1,1,1]
def t2734 := AffineClosure.positive t2733 l2733
def l2734 : Linear 13 := ![1,1,1,1,-1,-1,1,-1,1,-1,1,1,-1]
def t2735 := AffineClosure.positive t2734 l2734
def t2736 := AffineClosure.negative t2734 l2734
def t2737 := AffineClosure.negative t2733 l2733
def l2737 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,1,1,-1,1]
def t2738 := AffineClosure.positive t2737 l2737
def t2739 := AffineClosure.negative t2737 l2737
def t2740 := AffineClosure.negative t2732 l2732
def t2741 := AffineClosure.negative t2731 l2731
def l2741 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,1,1,-1,1]
def t2742 := AffineClosure.positive t2741 l2741
def l2742 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,1]
def t2743 := AffineClosure.positive t2742 l2742
def l2743 : Linear 13 := ![1,1,1,-1,-1,-1,1,-1,1,-1,1,1,-1]
def t2744 := AffineClosure.positive t2743 l2743
def t2745 := AffineClosure.negative t2743 l2743
def t2746 := AffineClosure.negative t2742 l2742
def t2747 := AffineClosure.negative t2741 l2741
def t2748 := AffineClosure.negative t2688 l2688
def l2748 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,1]
def t2749 := AffineClosure.positive t2748 l2748
def l2749 : Linear 13 := ![-1,-1,-1,1,1,1,-1,1,-1,1,-1,-1,1]
def t2750 := AffineClosure.positive t2749 l2749
def l2750 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,1,-1,1,-1,-1]
def t2751 := AffineClosure.positive t2750 l2750
def t2752 := AffineClosure.negative t2750 l2750
def t2753 := AffineClosure.negative t2749 l2749
def l2753 : Linear 13 := ![1,1,1,1,-1,-1,-1,-1,1,-1,1,1,-1]
def t2754 := AffineClosure.positive t2753 l2753
def l2754 : Linear 13 := ![1,-1,-1,1,1,-1,1,1,-1,1,-1,1,1]
def t2755 := AffineClosure.positive t2754 l2754
def l2755 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,1,-1,1,1,-1]
def t2756 := AffineClosure.positive t2755 l2755
def l2756 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,-1]
def t2757 := AffineClosure.positive t2756 l2756
def t2758 := AffineClosure.negative t2756 l2756
def t2759 := AffineClosure.negative t2755 l2755
def t2760 := AffineClosure.negative t2754 l2754
def l2760 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,1,-1,1,1,-1]
def t2761 := AffineClosure.positive t2760 l2760
def t2762 := AffineClosure.negative t2760 l2760
def t2763 := AffineClosure.negative t2753 l2753
def l2763 : Linear 13 := ![-1,-1,-1,-1,1,1,1,-1,1,1,-1,-1,-1]
def t2764 := AffineClosure.positive t2763 l2763
def l2764 : Linear 13 := ![1,1,1,-1,-1,-1,1,1,-1,-1,1,-1,-1]
def t2765 := AffineClosure.positive t2764 l2764
def l2765 : Linear 13 := ![1,1,-1,-1,-1,-1,1,1,-1,1,1,-1,-1]
def t2766 := AffineClosure.positive t2765 l2765
def t2767 := AffineClosure.negative t2765 l2765
def t2768 := AffineClosure.negative t2764 l2764
def t2769 := AffineClosure.negative t2763 l2763
def l2769 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,1,-1,1,1,-1]
def t2770 := AffineClosure.positive t2769 l2769
def l2770 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t2771 := AffineClosure.positive t2770 l2770
def t2772 := AffineClosure.negative t2770 l2770
def t2773 := AffineClosure.negative t2769 l2769
def l2773 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,1,1,-1,1,-1]
def t2774 := AffineClosure.positive t2773 l2773
def l2774 : Linear 13 := ![1,1,-1,-1,-1,-1,1,1,-1,1,1,-1,-1]
def t2775 := AffineClosure.positive t2774 l2774
def t2776 := AffineClosure.negative t2774 l2774
def t2777 := AffineClosure.negative t2773 l2773
def l2777 : Linear 13 := ![1,-1,-1,1,1,1,-1,-1,-1,1,-1,1,1]
def t2778 := AffineClosure.positive t2777 l2777
def t2779 := AffineClosure.negative t2777 l2777
def t2780 := AffineClosure.negative t2748 l2748
def l2780 : Linear 13 := ![-1,1,-1,1,1,1,-1,-1,1,1,-1,-1,1]
def t2781 := AffineClosure.positive t2780 l2780
def l2781 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,1,1]
def t2782 := AffineClosure.positive t2781 l2781
def t2783 := AffineClosure.negative t2781 l2781
def t2784 := AffineClosure.negative t2780 l2780
def l2784 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,1,1,1,-1]
def t2785 := AffineClosure.positive t2784 l2784
def t2786 := AffineClosure.negative t2784 l2784
end W113Vega13.C08

namespace W113Vega13.C08.N2694
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2694
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2694.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x100143298f18d20b78700,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13702012f02]⟩,⟨2,0xfbc47708c5d8bcba3ce0,0x2100100111100,[.raw 2 0x37df55f 6 0x13702012e02]⟩,⟨2,0x1c036b927deeb23521e00,0x211011000011,[.raw 2 0x3d75ff5 6 0x12f02013702]⟩,⟨2,0x15e1698cab1a55ef932e0,0x120100111100,[.raw 2 0x37df55f 32 0x2f73632351933102b0126642201be200a1a019618140f01960e048d17012e02]⟩,⟨2,0x1efc7fa888f2a2ae324a0,0x110101001102,[.raw 2 0x35ddf5f 23 0x13902019636062b012a0a1a3c193c18320e0a0d01af11]⟩,⟨2,0xad5ea0613ed09116d060,0x1121001010011,[.raw 2 0x177ddf5 29 0x53828361933282e0f2d032b0a2304181411120e020d1e093219013202]⟩,⟨2,0xbbdcbdde809075cfe2a0,0x1010010200111,[.raw 2 0x1df7fd5 11 0x192d012b012a1907012c02]⟩,⟨2,0x13696a0f768556a39920,0x1010010020111,[.raw 2 0x1df7fd5 39 0x3a93301af3201c83001c82e03c22d332b012a0a1f01aa180a1446100a0f02ca0e06d21b012c02]⟩,⟨2,0x6e1a6df9762b1eb4d200,0x120101001101,[.raw 2 0x37ddf5d 25 0x139022d363733322e022b6e230a2228180414120e040d3c15]⟩,⟨2,0xa9522e091fd7839bdcc0,0x1101001210011,[.raw 2 0x177ddf5 29 0x19b36062b28230421041a3e190c1302124011400e060d01c317013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2694.length) := [(0x199809cb86109c8141b00,3,14),(0xc17af09439de99185d80,3,38),(0x5c4de8f4fdce370e0f2a0,3,52),(0x888ae9a2f2c243df8980,6,42),(0xc570bc73729848406c80,9,31),(0x72078d9844951c6c6430,13,51),(0x44d100810cf74f7ece040,14,31),(0x62a356ac087a62fad00,14,43),(0x18279f416814d61d860c0,14,48),(0x29ce70fc9101a1bc617aa,14,54),(0x44c666530f2b0511b170,15,51),(0x8180dc4e82917ae335a0,16,43),(0xa5a42974e264cba9a740,17,25),(0x48fd20b5715a89025ba40,17,36),(0x1edaa30970215080567e0,17,48),(0x304acfde5a4aa0a3b9bce,17,54),(0x1bfff3368db8b2ee77920,17,55),(0x4511411e6dcc0349ab40,18,35),(0x1ac00ad6a95e324768f00,18,48),(0x8e19465212195fa77f90,18,51),(0x11188e1fed42507fa60f0,19,51),(0x40928312a941330c2e800,24,31),(0x2593d4ca5c36239f75f00,24,35),(0x9e554a685ad2663fcfc0,24,47),(0x2b34dbb086eb12e553f4c,24,54),(0x8cea9f7c54c37fadad60,24,56),(0x2fb8eda1c294686000e0,24,57),(0x1e91a7d598f9b4aa0edc0,25,35),(0x66e286a3a20588aeac40,25,43),(0x426946a3a28ecd76edc0,25,44),(0x320ccaf0d719df06b6500,25,46),(0x13f3b5fd07bd1d0928fa0,25,50),(0x246d50175846afbca8300,25,54),(0x277d675841218cdf72d20,26,46),(0x1f18e3b8002b463f1700,29,31),(0x3d01d7b90e1bbbd5e20,30,43),(0x2c2853657e85cb1101b60,30,51),(0x2d9c529abcb04b4e403f4,30,54),(0xdfe8d136ea9ec54c4a0,31,43),(0x35645448f0af0d9a69860,31,47),(0x494e626d75692c744240,31,53),(0x98e85b4740f1f1ae601a2,31,54),(0x56670cc7373eeb0065ac0,32,36),(0x25cab2e30f884f99b9e0,32,43),(0x9e55bc83d05364920b14,33,54),(0x2a1fcafd33e13435f4340,33,57),(0x255081e96e0e9443a840,35,42),(0x354d8a12f6d323872e9c0,35,55),(0x33bbfc98a68d3dd9184,38,54),(0x2e34c0cb629d59b5db0,40,43),(0x287dc3599bfbd7d44180,40,51),(0x14168c68a993c370c040,42,48),(0x5cfef852a3c7f645d50,43,43),(0x1c40000727b8b00c1770,43,45),(0x3a9d79dddfff6f534318,43,51),(0xcf781e78719490dab82e,43,54),(0x778ee1e02befd3bc3380,43,56),(0x236b98e7a6c78d491410,43,57),(0x6be54c0eaa6bf998682f0,44,44),(0x1dc49bb1c463c550e72d0,44,50),(0x5cf51568532f04dfa5d8,44,51),(0x11857063e817156581b20,45,45),(0xd16e843fb58c871c4cfb0,45,46),(0xd540fc7d01fe8ab898f5c,45,54),(0x10fda13087cc662993eb80,45,55),(0x28b0fd29052aa2ec14780,46,46),(0x271f49106e858a8bbd0c0,46,48),(0xd5ecf39496f5158ab550,47,47),(0x2ffbf521ac920df672a80,47,56),(0x6d6e767af185eb7b5f234,48,54),(0x11a51cc431ce77eb6d330,48,55),(0x754466e89cdbf33f2ee50,48,57),(0x50e47aa24f3909ed8da0,49,51),(0xb93957580c9a3aa76a150,50,50),(0x3244a97288ba5f88ac360,51,52),(0x1ca03c22998b1abf9bc9d,51,54),(0x4b0b901db640b36ae4818,51,56),(0x312d1226a0f325c50f8a0,53,56),(0x3f54892eb19157672c59,54,56),(0x79f1ccb61856ba4c47c70,55,55),(0x27d1ecf0512bf4997a7b0,56,56),(0x72348a80447ae0006fb70,57,57)]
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
theorem conclusion : AffineWireTree.Solves t2694 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2694

namespace W113Vega13.C08.N2696
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2696
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2696.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0xf890fc2d1a4fb3472f22190,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13702012f02]⟩,⟨2,0x127b5f8e6c198ecf9bac94f0,0x1002100111100,[.raw 2 0x1fdf55f 8 0x13a020304012f02]⟩,⟨2,0xf47f99cd0127c555c656000,0x2100100111100,[.raw 2 0x37df55f 6 0x13702012e02]⟩,⟨2,0x12ce99bae527cf805cb91da8,0x112011000011,[.raw 2 0x35f5ff5 8 0x12f02013a020304]⟩,⟨2,0x56c1fdfe2a4c4524718cd00,0x110211001011,[.raw 2 0x35f5f75 37 0x7d3903f43807b63601af3402c533193203db2e062b0b2806a01f461901be17119819013a02]⟩,⟨2,0x20ed62919828e91d104a27a0,0x120100111100,[.raw 2 0x37df55f 40 0x1e13a03903902933703c23604f135323303f43102932d2f2b162603e0201e0f5a0e0f851b012e02]⟩,⟨2,0xb044d421a390cdac9832280,0x1101001210011,[.raw 2 0x177ddf5 29 0x19b36062b28230421041a3e190c1302124011400e060d01c317013202]⟩,⟨2,0x21750eeee978155185896a20,0x110211000011,[.raw 2 0x35f5ff5 10 0x134020604013a020304]⟩,⟨2,0xe1ab51346543c9a47c4d548,0x1010010200111,[.raw 2 0x1df7fd5 11 0x192d012b012a1907012c02]⟩,⟨2,0x36dea36f3d82a61b261d888,0x1121001010011,[.raw 2 0x177ddf5 41 0x293397d3806eb3602ac3504bf3309972e02ac2d4c2b0b2602ac23049c1103900e1e0d0ac61b013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2696.length) := [(0xcd9f6405158b929c563c120,3,38),(0x22f028726033aeaf5473ed0,3,40),(0x37d0dd8a36e8694774cbefd0,3,56),(0x4c7a05035981159e266c93e0,6,17),(0x327c8e71fda4f4f151fbce60,6,20),(0x1fdf40db157800ddbdbffc40,6,21),(0x15a1c0150425bc84d4999cd0,6,32),(0xa1bdfccd3dd212edfb9f5c50,6,33),(0x2c5066385ebb0c596d7c42c,13,43),(0x10f08b76d0425f3e31f4cb28,13,54),(0x2905c5fd40c02e475e847f8,14,14),(0x353b049555db7519340cc1c0,14,31),(0x365d55613142ec0237c87038,14,45),(0x259fa9f6df3ee7904ce2caf0,14,54),(0x27b69b0eec834546e1dcdd58,15,54),(0x3e13fc4b8a9a9ae44ea2b8e,16,43),(0x269e215067b52fa0525a3a28,16,45),(0x1d627cca4b8593316a4866a8,17,17),(0x10eb055ed9c3c80a2e036670,18,31),(0x332bcb67210b84e5c37c78d8,18,48),(0x4267093c8d86b7a42e498a80,19,35),(0xfbea01f54892f9672de7580,22,31),(0x16c031c0ead5cad8f571c9d8,22,45),(0x6c791b2bd94bc305bc0bbe78,24,50),(0x1d2870515f6987bf307b42c8,24,54),(0x5a5d74b5c661182a79d0460,25,31),(0x36a318aa713d5fdc6f9b9cf8,25,39),(0x910b1d469e7efe78f2fb4a,25,43),(0x14c1a493991d27f50d3e0488,25,46),(0x1f0984c0071abe3699c3e250,25,50),(0x107bdfbaeb10f95a53ddc650,26,31),(0xa4cf3d70154ae2bcd0b9a680,26,36),(0x2a294f17fb66d97db5add44,26,43),(0x8163f52391dec8e3fd13740,26,46),(0x47f67e610535faab4ed6c200,26,54),(0xf7f4e7e945e3b1789eca430,27,54),(0x1dd6163a49246ae2e0cb400,29,35),(0x4bfe80545fc1f77782e3d5a,30,43),(0x61eb45ee6a03b974b47108,30,51),(0x732acf988de188757cf79690,30,54),(0xd1735d6cf0b8202096a7668,31,47),(0x5bcc1d26412f05a60c95d3f8,31,52),(0x68b35fe306ac5005bf94bc0,31,56),(0x5c6b4ccf8c04d2fa14630,32,32),(0x4795dbba9898b61591252400,32,36),(0x49d6274716e34c39c156b0b0,33,35),(0x581b565c190e70259cf0a800,33,36),(0x3051692a01d7946317545db0,33,54),(0xc1a5288c774d19c6d9f916,35,43),(0x18f20d4133e7232bead1acd8,35,48),(0x19c14f6060117427f04960,38,51),(0x4d071fb02dc9f61af86b40c,38,54),(0x980f1e9d7b47d526c804f6,40,43),(0x127d4f352da1293d112b89,41,43),(0x2bc9432be367b3588c74e3,43,43),(0x6a0f3f499009980173460cf,43,47),(0x5804498d955543f485ea886,43,54),(0x4839206b8f491c1a04a8ba4,43,56),(0x7707b8c2ab80ad61a18daf,43,57),(0xb0fb9b958855f6a82b5c90a,44,44),(0x380e2bccce23243a12e27aac,44,50),(0x5493a43e229746ae843ad024,44,51),(0xbfca717764044378fa8df8,45,45),(0x8faf6ae4f974d5b3c7b6afc8,45,46),(0x369bfbdad39dc7ccb950c1a8,45,56),(0xa72d8d9c49aa77a0aaaad164,46,47),(0x442f3f974bd6613f4e82bf8,46,57),(0x53fa74cec6d25c9223e09506,47,47),(0x17958802ce6ee2453d1b6064,47,56),(0x1dbf8c0a28d8cbeaf60261c,48,48),(0xa92719e1b07ab7eba4dd82b0,50,50),(0x434b128ff6c30ae438e4f6e4,50,51),(0x19cf0f7b9651de09eb08154,51,51),(0xcd9715508f21dc5f0fc99368,51,52),(0x34e8b512a5d08f13fd412fc0,51,54),(0x6a83895e85726cc789787888,51,56),(0x52508e71f49445c3dee06a0,51,57),(0xb781af3b52bdd3cbf1b6128,52,57),(0x3d7566dd07f63e61afe473a4,53,56),(0x328363b6e49bd008810481e8,56,56),(0x9bcc3e3e59508e0ddb3ba550,56,57),(0x2c26650e057105aa99634590,57,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t2696 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2696

namespace W113Vega13.C08.N2697
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2697
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2697.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0xac0ce5759acb83ea460af4e,0x211011000011,[.raw 2 0x3d75ff5 6 0x12f02013702]⟩,⟨2,0x19ec8e224dde17956560488,0x2100100111100,[.raw 2 0x37df55f 6 0x13702012e02]⟩,⟨2,0x1718c50df24a994fb414e484,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13702012f02]⟩,⟨2,0x8154e3b291e5a8e6e28768a,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12e02013702]⟩,⟨2,0x2068c1bcb3c881c178c099f2,0x120100111100,[.raw 2 0x37df55f 23 0x5392d360a35022b0a221a201218040f120e4613012e02]⟩,⟨2,0x25b2fb247578d10239fda280,0x110021001011,[.raw 2 0x35fdf75 21 0x13a02193919331932022b022a1e180a110a0e4b11]⟩,⟨2,0x1123529801e13f37973cb76a,0x1010010200111,[.raw 2 0x1df7fd5 11 0x192d012b012a1907012c02]⟩,⟨2,0x1e88573d832c32c5e539fee,0x1010010020111,[.raw 2 0x1df7fd5 39 0x3a93301af3201c83001c82e03c22d332b012a0a1f01aa180a1446100a0f02ca0e06d21b012c02]⟩,⟨2,0xa3cc8f5fe8cb79c39d1ec5a,0x1121001010011,[.raw 2 0x177ddf5 41 0x293397d3806eb3602ac3504bf3309972e02ac2d4c2b0b2602ac23049c1103900e1e0d0ac61b013202]⟩,⟨2,0x756c19af326c4f2c4a79e50,0x1001010120101,[.raw 2 0x1f777dd 23 0xd2b072a012602ac230a1a78183c0e02c50f0133020304]⟩,⟨2,0x2bd7999d19331eeb1ffe786,0x1001120110100,[.raw 2 0x1f5f5df 21 0x193919331932022b022a1e180a110a0e4b11013a02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2697.length) := [(0x643ef3de7e11abba5a63c84,2,42),(0x750394896b37373a41deab2,6,42),(0x14276db4ede8b496038034,13,43),(0xc8dc3529bb09683ef5af202,13,54),(0xdf35241a84413ed06e1568,14,14),(0x1cf9e8085f731e2617706e3c,14,31),(0x85736f326eef742ed3506a26,14,46),(0xbbfc4f80cb287ba2be85288,14,53),(0x3129d39a564acef28ad059d4,14,56),(0x1b0a16ad4673682ab2ae744,15,43),(0x304515a695ec9cf3967bcca,16,43),(0x14c09f1e9c720d760d7d4dd0,17,17),(0x26e45448a11cab6bb584aa8,18,51),(0x1da04e82395346dc6d81c30,20,24),(0x85e4041d62160054c38c48,20,43),(0x1c1fcbd0ede9ea7b4cb1332c,20,46),(0x26c4c2a4419370facdf57174,20,57),(0x87dfa4f1859d7897217af6,21,42),(0x485e86049a4294c32b697896,21,50),(0x272b87c3272b1b5f53c557c,22,24),(0x11d9e524c8bf8aacb15367d4,22,36),(0xf695ba8ccd69e3d406b4ce8,22,48),(0x18b4f9f0162bc351f58add2,23,43),(0x2f71d82d264b6162291f3e2,23,50),(0x128839103324e2fc8bcfb880,23,51),(0x3653c6598e7eb1c3e174bbf8,24,24),(0x1c14e21c164ebb146f54740,24,40),(0x2042734697349166725fc42,24,43),(0x17b8e1f70ce7813b606fd6e0,24,46),(0x1710fb51e7edbf375c35ac3a,24,47),(0xe9a4138c3a3875831d49be,24,52),(0x171a10f15a3eea8ea93ae726,24,54),(0x115e7989121a9fe3edcbd94,25,27),(0x9e59f90860d51fbf6c16cbc,25,29),(0x1d06e7a9f59e59c07315406,25,50),(0x1da02fac3ed7146449084d5c,25,54),(0x33091378eb68554939abce,26,43),(0xb469c0c9d536eda7ebb3336,26,52),(0x50294a5cc486adaa8be848c,27,27),(0x1064631e16e1e7b6cf7e188,27,42),(0x98205565aea14f6afd7e4ac,27,46),(0x2b2c1e219bfe0139cb01cbba,27,50),(0x23d2ded467f187cc183e3a4,29,31),(0x73bf0ea9f04442c43540ce8,29,36),(0x85a363839e0376beed43e48,29,51),(0x1aae2abde504f03ab1e30d6,30,43),(0x1158a29c6efb3c0b072f4ca,31,38),(0xa26d38ce04589eea17393aa,31,47),(0x1f43738a84ff62c689bcae2,31,51),(0x6f1bb6d7b26e93d5f5a1fa42,31,54),(0x1d2c6df20f9a3cd2282bdba,31,57),(0x15670551f336d2ab90087ee,33,43),(0x6a95a1bfbe548feff032a,38,43),(0x2de89d84d2a001168937112,38,48),(0xfbc5b3d56f8987310e0aa2c,38,54),(0x998c1cc9c98381b5ab41ac8,38,58),(0x2eb232bbc51c25bd9cfb69,40,43),(0x842acfc5d7f2310fa5c741,41,43),(0x4020346a5be3d0dbbe691b9,41,48),(0x5350b469ee91755326b82f,42,46),(0xf345d9faa15641d9c8d1107,42,48),(0x3aff340b51700ee0102b937,42,50),(0x6c7fc6b429a9049e70295f7,43,48),(0x1a36f094901bc607c4279f2f,44,44),(0x2cf67d54114157c2ebf4dffb,44,51),(0x838b142e379bb5675b9b8ff6,45,48),(0xb732d7b43fb21311e67ec034,45,55),(0x490b49b0fe6f62ac27c0d305,47,52),(0x654895a96de8dcac1dd6f648,48,54),(0x271c62553b6512137538208f,48,55),(0x4c448a52177abfb948615cd1,50,50),(0x4a95ace6d2cfefee834cee1,51,53),(0x722b2367a88e066add49329,51,54),(0x61d721661b5326f07c4d5207,52,53),(0x185dd2e838961c055b80c867,52,57),(0x2883645b5dacfa1c16ebe81a,52,58),(0x265d9b7be9e8f315e3573b18,53,55),(0x5ef1d0fb5422ab9c09c3b65,53,56),(0x228c45a6d9f10329d001e623,53,57),(0x3b26db3ae6ae87556f1d36a8,55,55),(0x1f525339376e8f33c900fe3a,55,58)]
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
theorem conclusion : AffineWireTree.Solves t2697 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2697

namespace W113Vega13.C08.N2700
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2700
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2700.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x19bf6836245ed5ef8541d3a,0x2100100111100,[.raw 2 0x37df55f 6 0x13702012e02]⟩,⟨2,0x1027ce98a0a3e5771f91866,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13702012f02]⟩,⟨2,0xde415e5bffd468012e2206,0x211011000011,[.raw 2 0x3d75ff5 6 0x12f02013702]⟩,⟨2,0x5507aa50ce8942c706c372,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12e02013702]⟩,⟨2,0x2948e5248b50dc26cce0e8,0x1021011000011,[.raw 2 0x1f75ff5 35 0x12e02048d3a048d38058a367d352f2b052a2f26019620321d641a01d211640f0c8e19]⟩,⟨2,0x2b6020f0caba7190ff1bd4a,0x120100111100,[.raw 2 0x37df55f 35 0x48d3a048d38058a367d352f2b052a2f26019620321d641a01d211640f0c8e19012e02]⟩,⟨2,0x44e44fb7241024d6ea7ab44,0x120010001111,[.raw 2 0x37f7f55 17 0x13a021938192e192c012b0126320c190d]⟩,⟨2,0x6067653e8ac3348be5ea38,0x1010010200111,[.raw 2 0x1df7fd5 11 0x192d012b012a1907012c02]⟩,⟨2,0x132d04779188cd6498fb91e,0x10110201100,[.raw 2 0x3dd7f5f 29 0x13202019b36062b28230421041a3e190c1302124011400e060d01c317]⟩,⟨2,0x125b9458f6e4b301b5d5188,0x1121001010011,[.raw 2 0x177ddf5 23 0x53a0f360a33142e012b0a2304180811060e0f13013202]⟩,⟨2,0x228796165a94c6c51176f6,0x110210000011,[.raw 2 0x35f7ff5 27 0x1340237383c2e022b02210220021a161802172e11640664037317]⟩,⟨2,0xde439b6839e5bab8b6a32e,0x1010010020111,[.raw 2 0x1df7fd5 27 0x5380f3305300a2e142d022b021f08180210020f0c0e2317012c02]⟩,⟨2,0x2883f2ca2261ba175e5ba,0x1000100111120,[.raw 2 0x1fdf55f 6 0x13002012f02]⟩,⟨2,0x2f415a7cdde6ca6c065c5a,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2700.length) := [(0x456b24593b35ff2e9fe4946,3,38),(0x8c0847515e3c8a274da714,3,40),(0x1f6c36bd8dabcdd9da7284,3,41),(0x33bcd3d5778b800e8c1f42,3,42),(0x91574a681d535ff5ebe20c,14,14),(0x54adf033e63b63d57369ccc,14,46),(0x106f1bee6e789055253b1f2,14,52),(0x582ffa4435e441cacb3ca6,15,48),(0x525edf7ca818c7f3b2201ca,16,48),(0xf903f2334df67a887e12f0,16,55),(0xb9b7389cc89d91a905d24,17,17),(0x3ecf6b7600390ec0a1170b8,17,19),(0x9a35058c358d2df903516,17,43),(0x4605fda51b0158a5de6fdaa,17,44),(0x8d0011f2bf68b4ee0e487e,18,51),(0x18b8c5efae5efbfeaf443b6,18,54),(0x17f62a95b75c140146edee4,19,51),(0x2a0d04e2dc5420ffbe24300,20,25),(0x6b569db8b09b500bf466bc,21,50),(0x1cb5d22a06f5db97ae06030,22,24),(0x600b1486eaf13999e0c9964,22,36),(0x386ec0f504100e9eeb1adc4,22,46),(0x18a49e80986e969b0d52540,22,52),(0x2367044da17cf4cc0d37b7c,23,25),(0x242a3e069febd727fc0683c,23,35),(0x1b32f7177ed9617c87151c,23,43),(0x9268107ac245cc46dfd022,23,44),(0x3b82a5a34efcb14020ed792,23,47),(0x1f4705e5da1105e8ca83392,23,50),(0x219f15262870afdc5c3e76,23,56),(0x2daecd9b2b83ddb1765d8,24,38),(0x19728ef0023cb7ff828222,24,40),(0xe6f7afad08e3e8f3ef4a2,24,41),(0x1cd73ed888930e9de14574,24,42),(0x11d47a63ad76846f027d22,24,43),(0x5ebadc4802b54d07738bc,25,30),(0x2d5782a89faad3bbafa044,25,31),(0x2715b3ada1dccb572f84e4,25,33),(0x839426b418718eea72a268,25,43),(0x3142b5eefc8ce5b2a14b11e,26,51),(0x2ffcae160e08f59ec9ce300,26,56),(0x8e8985dd5fbbd941bd91f4,28,36),(0x4aaae082681b4ebb44bfe26,29,52),(0x9611f0036c55a8fa4f72e3e,30,56),(0x1f3224a1ab4ef16f04c672,31,40),(0xbb4efa578819aa9486316,31,41),(0x146f82786b28f5b5ab78f0a,31,47),(0x88e8420e5efdb6daf62340,31,51),(0x498faf6a2996c9af956916,31,54),(0x547551a368b0cc54710e0,32,43),(0x3a9b870f851f6279914c58,32,44),(0x2626583793bb842249480f6,32,50),(0x10f32ea87aaf0216af3ea18,33,51),(0x22f15be4bbf71db5ee7f476,33,52),(0xac8f4a6aec0ad64d7566e,36,38),(0x99db283d9dc72f8ee4bf3a,36,40),(0x189cba4410024152a2093,38,43),(0x3fd90fa806e9ec6994a6a3,38,50),(0x86f7379ab6d9ef1e3e95e2,38,51),(0x1c80b4df819bb2f0f83148,38,56),(0x63c11e488a6f96a253234,40,43),(0x1aa23e250de9c2fae0bc6,40,50),(0x6fcba8e454c47785fadf73,40,56),(0x791daa9e7802a28ea4403,41,43),(0xc7bbf5b0bec206da5d5d4,41,48),(0x1d2aebaf19aa340c90e51b,41,51),(0xe388ddb796a476345515d,41,58),(0x12b423d674889a965697f5,42,46),(0x54104b0fb424b55bddf4de,42,48),(0x22830bec03ec27e8e42acb,42,51),(0xe90236c829bf6f376e260,42,54),(0x6a2cb7d839abd8c3655b41,42,56),(0x4b29ad9b9f81987f0218bc,43,51),(0x12f1e369d6e3416adb906a3,43,54),(0xbc594ae999539d7e587269,43,55),(0x190c46e19ce9a763b378fe,43,56),(0x37bd59de291b91ebf89f2ee,50,50),(0x801a1af6b281313cd8b0547,55,55)]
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
theorem conclusion : AffineWireTree.Solves t2700 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2700

namespace W113Vega13.C08.N2701
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2701
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2701.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 22 → CachedRows.Data := ![⟨2,0x10844ce0ad12f1a12dfeb71c4,0x110012000111,[.raw 2 0x35f7fd5 8 0x13902013a020304]⟩,⟨2,0x1e88ba367956165889d5aa5c,0x110012001111,[.raw 2 0x35f7f55 8 0x139020304013a02]⟩,⟨2,0x199e5ca95a76a941bcdc66ea,0x1001102111000,[.raw 2 0x1f5f57f 8 0x13a020304013902]⟩,⟨2,0x3f43b288f6a04ed6e0c484c4,0x2100100111100,[.raw 2 0x37df55f 6 0x13702012e02]⟩,⟨2,0x7a3b02b03b42ce10422603de,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13702012f02]⟩,⟨2,0x275e55de780f031f9ca245fe,0x110210000111,[.raw 2 0x35f7fd5 30 0x3c392838283714356434032b081f161b18180e10100e01c317013a020304]⟩,⟨2,0x69f1239fd6b0794b66be058e,0x1001102110000,[.raw 2 0x1f5f5ff 8 0x13a020139020304]⟩,⟨2,0x12a38a25a01af7f2b926ca36,0x101101211000,[.raw 2 0x375dd7f 11 0x12c02192d012b012a1907]⟩,⟨2,0x5a81f002c7216bf6b784432a,0x121011001011,[.raw 2 0x3775f75 15 0x12f0203041938012b0126320c1909]⟩,⟨2,0x76d6e38a1124568c540c1c1e,0x1001201110000,[.raw 2 0x1f7d5ff 21 0x13a020f360535052f012b0a1f08180410060e1e11]⟩,⟨2,0xc4c0aada54496a4b8ed6541a,0x120100111100,[.raw 2 0x37df55f 27 0x1939193819374b361935042b042614200a1a0a180a0e7d17012e02]⟩,⟨2,0xb4a412b00ce56a0b77b1a26,0x20110101100,[.raw 2 0x3fd775f 23 0x132020f360a330f2e012b0a2304180611080e0a030f13]⟩,⟨2,0x1dc7829b456d9b3cb2a70130,0x11011200011,[.raw 2 0x3d75ff5 32 0x2d380a3637324b2f3c2e462c022b3223081f161908161015021201911b013702]⟩,⟨2,0x3a528d79e414f531788c83fa,0x1000100111120,[.raw 2 0x1fdf55f 6 0x13002012f02]⟩,⟨2,0x5c761599ca601233fe3566dc,0x1010010200111,[.raw 2 0x1df7fd5 11 0x192d012b012a1907012c02]⟩,⟨2,0x32fe05a3fbcc9dbf13babc34,0x1121001010011,[.raw 2 0x177ddf5 23 0xf360a330f2e012b0a2304180611080e0a030f13013202]⟩,⟨2,0x18b546b50cb77491824dd6e8,0x110010200111,[.raw 2 0x35f7fd5 10 0x139022204013a020304]⟩,⟨2,0x217e726d8fffcf90957bcc12,0x20100111100,[.raw 2 0x3fdf55f 15 0x1938012b012632031909012e020b04]⟩,⟨2,0x3b3ad426c9b5e0589a8531bc,0x1101001210011,[.raw 2 0x177ddf5 29 0x19b36062b28230421041a3e190c1302124011400e060d01c317013202]⟩,⟨2,0xbedd0d8806d33a01855ad44,0x20100110100,[.raw 2 0x3fdf5df 15 0x1938012b01261907012e020b020306]⟩,⟨2,0x95d81d17de08bab4fdd0c54,0x1000100121110,[.raw 2 0x1fdf757 11 0x13002192f012b01261907]⟩,⟨2,0x3852ba191ffbd2edb8587d82,0x110101020010,[.raw 2 0x35ddff7 29 0x13302122b032604a623461f1e1a01dc18461646126e0e01c80304f115]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2701.length) := [(0x8c2b9feebaa5e93ad68ae9a8,3,40),(0x3135a37d838b6ec673641a74,13,14),(0x58c16a57a1b9d84b2fef4e8c,14,14),(0x6aed336c89035ca3219c144,15,43),(0x1e9da249b1305fa73360ec12,15,54),(0x7145f7299970cad8f3391934,16,26),(0x3698eae0a7f776f9cca95700,16,43),(0x24df985e6c26077428a2764c0,16,45),(0x6a0019c101ca59bb98d1ca5e,16,48),(0x16fb71dd747ca5124bd5a340a,16,55),(0xa16755a97930cf2901649190,17,17),(0x1a6c68fe45c252297036ad94,17,19),(0xab4b04585c30cd2105d469c,18,43),(0x8e9acc32016258f030b4ea6a,18,54),(0x177bebd05465b70390eff4b20,18,58),(0x8301783a9d9b7e84811cecde,19,54),(0xde42680f7a96261dcccd30b6,19,55),(0x8c6d6cfc9be468ca1597869c,22,24),(0x544721540b91c2c0a56d31bc,22,25),(0xd096aad312039ae546d5806,23,43),(0x900086349ae2b7f2171afcb8,23,54),(0x1837cd1af661cd4c5823f260,23,56),(0x54cd55a9bdb67f6271f5b520,24,27),(0x2625955071500d467fbcc1188,24,30),(0xa02642561f93ee2299e565c,24,40),(0x1177c6d11aaa0fa0973b6276,24,42),(0x24700ddd90fcd5314e4a5cec,24,43),(0xcdd3dc94f3a8821981f01a,24,47),(0x664f6a409d489abcffbc82dc,25,29),(0xbaf908fd05149c73ab74e0f2,25,53),(0xe987364605f2669c2e23b2d6,25,56),(0xef565fa71f836b7440af86f0,25,58),(0xa49eec05ae2ee3c74331cc6,26,43),(0x2ea9781bb363f184a98f2e18,26,51),(0x40d56dc402a5cf483fc43046,27,52),(0x32afabb568e5957635e0b3e4e,27,57),(0xd372e60f0eadb94bc64ee210,28,51),(0x1c335514805f2914ca96b20c,30,31),(0x265ee2547b72baf4f13f4292,30,43),(0xe664b9638ed567b24df254ac,30,51),(0xa764215eb452111ae53de2,30,52),(0x8b8c1e7533275dd1d0734eec,30,54),(0x19cc9bf217cfe2c5bace1204c,30,56),(0x1dae8ba21e0abbdb02a35168,31,31),(0x4de2f0e6ba256231e7f3328,31,43),(0x2f8db839bd4dcdd8c1c4cf724,31,47),(0x5e1f9ff601e1080bc2d77dba,31,49),(0x3758371766e7458e9727f988,31,52),(0x1beecaa24ee08944fe7c76260,31,57),(0x104ff2117c3386a50275da7d0,32,55),(0x1580f00efd62c86b32730c2,33,43),(0x545535777019bf74d945e488,33,51),(0x36cfe1b46fa08a28f6be3a510,33,54),(0x13b1bf16d692a86c0d901e530,33,57),(0xf63e8323abd9d97ef462436,38,51),(0xa15ecfdd74563214b1019f3,38,52),(0x267f060fa8e580f4950deb8f,38,54),(0x1f34ce6a21fd566ca94fc63,40,43),(0x20532a98950894c257e8ff4e,40,56),(0x1c6b3cff2e528f320c2703ff,40,58),(0x3bfca8a233d71a13c5fa4f1,41,43),(0xd2d81d9360a1d8758d88961,41,48),(0xfaad95c55a9899c4462152,41,54),(0x2205cf07e8b3b35a46375b,42,43),(0x18be2e994255d1e94729af98,42,45),(0x3c88fdce7d997dde7c2f8015,42,54),(0x2631598a10ad7a1b96a8d15b,42,56),(0x3c0d0d8d0b0094c602fb5be,43,43),(0x2c12a22a3e0522b6d7a6a1149,46,46),(0x35970329f7ed84630f1cc07c8,50,50)]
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
theorem conclusion : AffineWireTree.Solves t2701 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2701

namespace W113Vega13.C08.N2702
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2702
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2702.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x852d052022c7de13619388d8,0x110211000111,[.raw 2 0x35f5fd5 19 0x1933022b022a141f0a1e0a180a0e4b0f013902]⟩,⟨2,0x25ceb1c0f37c2c7d31055436,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13702012f02]⟩,⟨2,0x7461a6893641e7c21af00a7c,0x1002100111100,[.raw 2 0x1fdf55f 23 0x1e391938012b02210c1802160c110a0e28033c13012f02]⟩,⟨2,0x4ad86cfb116bbd1f32bd57ba,0x1002100111000,[.raw 2 0x1fdf57f 8 0x13902012f020204]⟩,⟨2,0x456e9dd44217eaf8fc9ce45a,0x1001200111000,[.raw 2 0x1f7f57f 19 0x139021933022b022a141f0a1e0a180a0e4b0f]⟩,⟨2,0x17af38d4563b1b3bd89f0382,0x112011000111,[.raw 2 0x35f5fd5 8 0x12f020204013902]⟩,⟨2,0x52fb3de4a2211840167e7b9a,0x112011000011,[.raw 2 0x35f5ff5 23 0x12f021e391938012b02210c1802160c110a0e28033c13]⟩,⟨2,0x63575fa17f184f92ebd748e6,0x120100111100,[.raw 2 0x37df55f 31 0x3238323701e1363235193332310c2b07265a201e1a3218460e02f719012e02]⟩,⟨2,0x18149c736fd704bfa4e75306,0x1001201111000,[.raw 2 0x1f7d57f 31 0x1390206042d380f373c3405330a31022b121f061b041a1018160e3c0b7319]⟩,⟨2,0x36b1f6b2891cc474857caec0,0x110210000111,[.raw 2 0x35f7fd5 31 0x2d380f373c3405330a31022b121f061b041a1018160e3c0b73190139020604]⟩,⟨2,0xd4f4ddd7b35d22932da2968,0x1101001210011,[.raw 2 0x177ddf5 29 0x19b36062b28230421041a3e190c1302124011400e060d01c317013202]⟩,⟨2,0x1c7a175e5c05b87766dd1eb4,0x10110201100,[.raw 2 0x3dd7f5f 29 0x13202019b36062b28230421041a3e190c1302124011400e060d01c317]⟩,⟨2,0x81dc05272e814a0d7b206f4,0x1010010200111,[.raw 2 0x1df7fd5 11 0x192d012b012a1907012c02]⟩,⟨2,0xed0599e6576ac22de583f9e,0x1010010020111,[.raw 2 0x1df7fd5 27 0x5380f3305300a2e142d022b021f08180210020f0c0e2317012c02]⟩,⟨2,0x338180986ccda99dfcd62e18,0x1121001010011,[.raw 2 0x177ddf5 27 0x1e3919361933192e022b1e23062104160e11160e0a0d4117013202]⟩,⟨2,0x32570643852287c7731966b6,0x1020100110100,[.raw 2 0x1fdf5df 15 0x1938012b0126320c1909012f020304]⟩,⟨2,0x100bd49142ce863a241f0122,0x1121000010011,[.raw 2 0x177fdf5 23 0xf390f360a33012b0a2304180e0e0a030f110132020604]⟩,⟨2,0x12262d7eebd56883e92d5688,0x1001010210101,[.raw 2 0x1f77ddd 23 0xd2b072a012602ac230a1a78183c0e02c50f0136020604]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2702.length) := [(0x249e53243c9fb407e5d4b5ea,3,40),(0x1eaaf4621cff1695a262b5bc,3,42),(0x6743894cbbe7f463e5686750,13,14),(0x15617701bb7aec9689736a5e,13,51),(0x29ae542bc47072442fa5edf4,14,14),(0x5c821d3ffc5c3f410197f598,14,26),(0x16d29308b401746d8de4c538,15,54),(0x51b73f3fb28a67cd16e4914c,16,26),(0xef2ca531dec6029df28aeb4,16,43),(0x102f3ecd72bcfe8d7a2cdba8a,16,45),(0xb5c8ab3f2f499c7f91cbec12,16,55),(0x92120ad2a313eba778408654,17,17),(0x3987b5d38f206c4383668082,17,48),(0x4d2b4197fc864c581101ce78,17,54),(0x80a6590661af2e29cfdc8386,17,56),(0x15cc53d9d35b38778e55157d0,17,57),(0x3661fe2327d7e9cc3baa01cc,18,32),(0x44047452d216dd5207bb164,18,43),(0x4cade496ab2a8334e9910004,18,48),(0x3a50abafe9107a5823b4cd2,18,51),(0x2c2d3afccf70982e6caf707c,21,31),(0x6684f08a627f5181ec1c3de4,22,31),(0x390a58d23dc4a3205bf5b20e,22,45),(0x1508e3f50f3b915cc2ea61814,23,57),(0x4eb5a0eb28d4c4a631f88e30,24,25),(0x2aae12c7403c4ef4ff7ffd6,24,42),(0x8d4adfa18ecb2b9259aeb9e,24,43),(0x1c56f2a18fd48e2eef10338d8,24,50),(0x175a4c4697c23246483dec480,24,56),(0x518e0a08d52f25846d9a226c,25,26),(0x193f70847ac036d149854380,25,29),(0x1bec23caee4cd9faf93d5694,25,33),(0xffb3328de19d6bb23816be,25,38),(0xcc9b3e47e34b10ed1fb0b14a,25,53),(0xdbc4e8c7e488ff3395ec1f8,26,43),(0x745916ae6d3f0173cb0669e8,26,45),(0x5dfc2e87813d2be99c2936ac,26,51),(0x10a841a78446a2dc03b8183f6,26,55),(0x921079d14cd61c56bf51bb0,27,30),(0x1d49697629d4bad9a84d1dd52,27,52),(0x7800bda30925d3a8af150a34,28,51),(0x402376f08d3b601f9159c99c,30,30),(0xdf2978875f8372e435d7bbf8,30,31),(0x1d31e711469564c4a55c6344,30,43),(0x61947b387b31a350aa9fd9e6,30,52),(0x119bdd3ec4d58d547c9ecc064,30,56),(0x17c4f87a19a5d8db71a632c0,31,32),(0x502f10bd75bb9885895dae0,31,41),(0x3f4f3535a2c0fd685e5c56e,31,42),(0x10b19820394799304295be4a,31,43),(0xa973b77ba2ffaa2e76f4b18,31,56),(0xa081fe4ff6d36bd60eb1694,33,35),(0x259333ac75d74a2e1c269baa,33,45),(0x11c7f3afa631c6e26a89b69ee,33,54),(0x130f6ae88bdd3511b1595ea4e,33,55),(0x58307177e2b202384be8f3e6,35,41),(0x4df912da675b57f8afa38ca6,35,42),(0x14050c1ec774d8eb86750867,38,54),(0x76a8f1c3cd153c8511da45,38,56),(0xce409423eedd05d4cc565c9,38,57),(0x2168db3d613daa9e629eae5,40,43),(0x147a4bcca9996217629b696c,40,45),(0xa029577bb62da468ad67909,40,51),(0x1e87956445b2a629539661b,41,43),(0x17b9e4c26bcc1436f5301cd6,41,51),(0xa44d9cbccf54b91e2763501,42,44),(0x1d4a82ef662f4fb489a4a2c,42,47),(0x13e3c1f5009eb9f23e9d6ad8,42,56),(0x17b1362bc279c372eaf3225,43,43),(0xa0774f9d37283aa5cb063ff,43,44),(0xdd1300c51307cba73809a84,43,52),(0x4ed005fd83b6f5f031cb7b3,43,53),(0x4b0af28c71968926d7213b9e,50,50)]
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
theorem conclusion : AffineWireTree.Solves t2702 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2702

namespace W113Vega13.C08.N2703
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2703
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2703.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x41922,0x1102100111100,[.raw 2 0x17df55f 23 0x2d360535022b0a22141818110210120e020d3c13013702]⟩,⟨2,0x1f1ee,0x1120100111100,[.raw 2 0x17df55f 30 0x1af364b324b300b2b06260a200a1428110a0f460e01c80c01c817013702]⟩,⟨2,0x367d0,0x12011000011,[.raw 2 0x3df5ff5 23 0x137022d360535022b0a22141818110210120e020d3c13]⟩,⟨2,13334,0x101101211000,[.raw 2 0x375dd7f 11 0x12c02192d012b012a1907]⟩,⟨2,0x1b05e,0x110210000011,[.raw 2 0x35f7ff5 30 0x134024b3746324b304b2e032b0221022002180217021502145c1101a019]⟩,⟨2,63308,0x10211000011,[.raw 2 0x3df5ff5 25 0x1370224042d360535022b0a22141818110210120e020d3c13]⟩,⟨2,87372,0x1010010200111,[.raw 2 0x1df7fd5 11 0x192d012b012a1907012c02]⟩,⟨2,0x19e53,0x1101001210011,[.raw 2 0x177ddf5 29 0x19b36062b28230421041a3e190c1302124011400e060d01c317013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2703.length) := [(908,0,0),(3469,0,1),(2784,0,2),(2510,0,3),(2870,0,4),(2299,0,5),(3228,0,6),(2024,0,7),(2829,0,8),(2717,0,9),(2402,0,10),(3060,0,11),(2629,0,12),(1527,1,1),(2887,1,2),(2593,1,3),(3527,1,4),(2098,1,5),(3037,1,6),(1533,1,7),(3130,1,8),(2698,1,9),(1757,1,10),(3689,1,11),(2746,1,12),(839,2,2),(0x39a97b,2,3),(4067,2,4),(2175,2,5),(4218,2,6),(926,2,7),(3035,2,8),(2675,2,9),(2142,2,10),(3496,2,11),(2682,2,12),(0x7fe4f2,2,36),(0x6c0c5,3,3),(2567,3,4),(2735,3,5),(3012,3,6),(2578,3,7),(2957,3,8),(2918,3,9),(2627,3,10),(0x9a526f,3,11),(2747,3,12),(0x1f027,3,14),(0x1e4bb4,3,17),(0xa05d2,3,24),(58362,3,26),(0x19bb0,3,43),(0x13afcd,3,45),(0x9de97,3,48),(0x19fc27,3,51),(0x35fb6,3,54),(1040,4,4),(2624,4,5),(2122,4,6),(2772,4,7),(2064,4,8),(2378,4,9),(2547,4,10),(2459,4,11),(2693,4,12),(1541,5,5),(3209,5,6),(2632,5,7),(2777,5,8),(2849,5,9),(2996,5,10),(2282,5,11),(2583,5,12),(1404,6,6),(2444,6,7),(1162,6,8),(1496,6,9),(3560,6,10),(2570,6,11),(3035,6,12),(0x122f5a,6,54),(1810,7,7),(4179,7,8),(3972,7,9),(2344,7,10),(2632,7,11),(2431,7,12),(0x1e8352,7,54),(895,8,8),(2101,8,9),(3572,8,10),(2109,8,11),(2991,8,12),(1161,9,9),(3411,9,10),(2106,9,11),(2843,9,12),(1183,10,10),(2746,10,11),(2448,10,12),(2102,11,11),(3326,11,12),(8050,11,43),(1415,12,12),(0x7001f,12,25),(0x150423,12,31),(89216,12,43),(0x37e62,12,45),(0x330015,12,48),(95137,14,25),(85071,14,31),(0x103d78,14,36),(3656,16,43),(0x6d50c,17,35),(0x21f2ef,17,36),(48790,18,31),(0x508da,18,45),(0x408cd,18,48),(15140,18,51),(56851,24,24),(0x9ef3d,24,35),(0x22ede5,24,36),(37966,24,45),(0x1f8b3,24,50),(0x2d194,24,52),(0x20279,24,54),(5064,25,38),(47905,25,43),(0x32b82,25,46),(5092,25,51),(0x326f9,25,54),(35971,31,43),(0xbd053,31,52),(0x5bb95,31,54),(0x2ce20,32,36),(0x66ddb,35,36),(0x12b6db,35,46),(0x2f6fa2,35,48),(0xefc78,35,51),(0x19a4d0,35,52),(0xc0887,35,53),(0x14bd0e,35,55),(0x2b1f3,36,43),(0x1da15f,36,45),(0x110229,36,51),(0x53605f,36,54),(0x5271a3,36,55),(4655,40,43),(31243,43,45),(53954,43,46),(19988,43,51),(58770,43,52),(46940,43,54),(0x26c56a,45,46),(0xf4325,45,50),(0x1f2f6,45,52),(0x9ec4a,45,54),(0x25a8d9,46,55),(0x831a8,48,52),(0xd1c2c,51,52),(0x288b9,51,54),(0x141f4c,54,55),(0x960cb,55,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(23,![38,8,28,0,-35,12,2,-40,10,7,-9,-16,7]),(41150,![1,3,2,0,0,0,-3,2,1,1,-4,3,-1]),(673,![13,37,39,3,-2,-4,15,-40,-5,-9,-17,13,10]),(418,![2,-9,6,-1,-13,15,8,-18,5,0,7,-40,-9]),(1878,![15,17,29,7,-15,4,-40,31,-39,-28,25,-17,7]),(754,![22,-7,40,0,-17,8,-7,-2,6,7,-19,-3,-5]),(1460,![6,27,3,0,4,-25,-18,5,8,-2,-12,40,11]),(1656,![3,0,14,0,4,3,40,-35,-15,-15,4,25,4])]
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
theorem conclusion : AffineWireTree.Solves t2703 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2703

namespace W113Vega13.C08.N2708
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2708
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2708.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x1506f677c5e2d0560755f4,0x110012000111,[.raw 2 0x35f7fd5 8 0x13a020b04013702]⟩,⟨2,0x187bbec049287141f963c,0x1010012000111,[.raw 2 0x1df7fd5 8 0x13a020c04012c02]⟩,⟨2,0x5e596c6767caee9515fd0,0x1010010001112,[.raw 2 0x1df7f57 11 0x13902192c012b012a1907]⟩,⟨2,0x16c5ed6b8f761ba16dbddc,0x110010002111,[.raw 2 0x35f7fd5 6 0x13802013702]⟩,⟨2,0x296e85dae17481f96a562,0x1010010002111,[.raw 2 0x1df7fd5 6 0x13902012c02]⟩,⟨2,0x28cb7672d0ecbf9b5b98c,0x1001102111000,[.raw 2 0x1f5f57f 8 0x13702013a020b04]⟩,⟨2,0x10b9dd79561e0b520bec6a,0x101102111000,[.raw 2 0x375f57f 8 0x12c02013a020c04]⟩,⟨2,0x11222671391992ed8e13c,0x1001101110002,[.raw 2 0x1f5d5ff 11 0x1937012b012a1907013802]⟩,⟨2,0x43553d0b4500cdfc37cc6,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0x7b524e3595f4fbe199ac0,0x111011000021,[.raw 2 0x3575ffd 6 0x12f02013002]⟩,⟨2,0x17dd294383256aae4110e,0x1000100111120,[.raw 2 0x1fdf55f 6 0x13002012f02]⟩,⟨2,0x99f5c90e49f20257ab372,0x101121010001,[.raw 2 0x375ddfd 10 0x1360134012c06012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2708.length) := [(0x7234608fc97119a336cbc4,11,17),(0x163074df082043e9a63e8,13,43),(0x21d42c8cc096758172504,13,53),(0xf0924059200b4c084bc20,14,14),(0x1a7684200bb0cd81939794,14,24),(0x2b6ae9bec97865b9f7f176,14,48),(0x5cb8b51396cc14351a7ae0,14,58),(0x9a7e5b934e5f47c791694,16,56),(0x1ed3cb6df9a0ebdd01982c,16,57),(0xcecd4c5dbc119331cfac,17,17),(0x17874225525f293654f3a,18,52),(0x2bde943f8f6b7cf3069818,20,24),(0x68a552c449b70528c3bed4,20,35),(0x7c90546a7163f827fe004,20,51),(0x141b328ba087317f16d152,20,52),(0x47e47f1e0f0493d544f48,21,51),(0x376dc989741a821e5b26ac,22,35),(0xbabda267a8f3859d747e2,22,47),(0x3761239a8571af81a7ee4,22,52),(0x7d3c8abb0b3162e9aac16,23,52),(0x7d55bfff93aeeee54ae08,24,24),(0xeb9f85e6463be64a0cda,24,43),(0x84ebab5325ef5ca842e8a,24,45),(0x136dde79bdaca3cc86f8cc,24,48),(0x1c24e22841cdab3eb6a46,24,50),(0x2a9c23150796d8dca78828,24,51),(0xf7c0e3094e33035253da,24,53),(0xa8ddb5b9309f485cb14e40,24,58),(0x562b2cec55400475ac9bb8,25,34),(0x20f79aaf6446304f15400,25,43),(0x40c9abcb3837662214f18,25,50),(0x11ea36c5904acaf78fda00,25,53),(0x17f6b8995e77f6be53458,26,43),(0x23cef99e140898f8c529d8,26,51),(0x34c040390ad08d01d93b68,27,35),(0x7eac65d3202fa6956654,27,43),(0xbf6411937e39ebc0eb9ba,27,45),(0x14846dcfdd1c048fe7cc92,27,51),(0x2acb5a5aa8bfedfd5c584c,29,35),(0xadc758fc6fe824dab3f3e,29,46),(0x25351edd2ddd98f564560,30,43),(0x10615a1f2b4c340feffe16,30,51),(0x18d4e8e26e061449c938,31,43),(0x29c124e080a4ef9b229df4,31,52),(0x6b9253446f9936c372dec,32,56),(0x15e70fc473ab06e03bda68,33,35),(0x55e97eaba767f02e594772,33,51),(0x1252d65128cb1981492cc4,33,52),(0x408d071b761e6dca041c78,35,53),(0x42dd5a8ffe9aae7953eb,38,43),(0x51dbf9d45fb2da20e412,38,48),(0x1fcb137aab0680dcc9590,38,51),(0x238a51d76649ffde12a29,38,53),(0x5e556764769506f65ec3,39,45),(0x26b4157e56a86a33df9d,40,43),(0x61010253e6f7def0b6fc9,40,55),(0x8787ad6340e4d17fc2763,42,51),(0x62d1f01877c8a45ab983f,42,52),(0x2f084a6ee4d690df0583b,42,56),(0xf7339f89c5a3684f262,43,43),(0x79f20d48572a202e180c4,43,52),(0x6d4638c992c74b7da9613,43,56),(0x82a1710439ed9ea8263fe7,44,50),(0x1c092ccdab31a856d4562f,44,57),(0x48269ecdfe51028d8b5b5e,45,50),(0x36e65e3aa47d5ed8872f8f,45,56),(0x22063116fdfc6efdb8992c,45,58),(0xd8499dc103da6b606d41d,46,46),(0x39bf350838f97187d7992d,46,47),(0xa814bde155a1b15515f446,47,58),(0x4f3db596f5c1e1354ce08,48,51),(0x336e0c9439396827eabf11,48,56),(0x121dfe3d7e211f42898b7e,50,50),(0x89d8f80a3a873b7f87d07,50,52),(0xacffc20bc39148d4dcdab,51,58),(0x3d432e22c831aaacac072a,52,57),(0x147c88c7b327163cab42ae,53,54),(0x6d53a60043afe5703a5aba,53,56),(0x2ffcc1100961d76f6b2db7,56,57),(0x2d91815ee8055f51bd6d42,58,58)]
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
theorem conclusion : AffineWireTree.Solves t2708 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2708

namespace W113Vega13.C08.N2709
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2709
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2709.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x569ef,0x110010002111,[.raw 2 0x35f7fd5 6 0x13802013702]⟩,⟨2,0x3f133,0x1010010002111,[.raw 2 0x1df7fd5 6 0x13902012c02]⟩,⟨2,9926,0x101101112000,[.raw 2 0x375d5ff 6 0x12c02013902]⟩,⟨2,44056,0x1001101112000,[.raw 2 0x1f5d5ff 6 0x13702013802]⟩,⟨2,0x29725,0x1121001010011,[.raw 2 0x177ddf5 29 0x2d3a2d392d332d2e0a2d022b5a23161d02121411140e020d6419013202]⟩,⟨2,11411,0x20110101100,[.raw 2 0x3fd775f 29 0x132022d3a2d392d332d2e0a2d022b5a23161d02121411140e020d6419]⟩,⟨2,40942,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,29750,0x111011000021,[.raw 2 0x3575ffd 6 0x12f02013002]⟩,⟨2,80998,0x1000100111120,[.raw 2 0x1fdf55f 6 0x13002012f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2709.length) := [(11973,0,0),(24003,0,1),(23545,0,2),(23400,0,3),(23364,0,4),(23727,0,5),(23498,0,6),(23449,0,7),(23677,0,8),(23319,0,9),(23209,0,10),(23881,0,11),(23673,0,12),(11934,1,1),(23940,1,2),(24583,1,3),(24287,1,4),(22742,1,5),(23053,1,6),(22344,1,7),(22816,1,8),(24190,1,9),(23482,1,10),(25534,1,11),(24904,1,12),(0x21c3f0,1,14),(0x19dda,1,52),(11932,2,2),(23917,2,3),(24575,2,4),(22426,2,5),(23796,2,6),(22674,2,7),(22474,2,8),(25180,2,9),(23614,2,10),(24818,2,11),(25180,2,12),(10768,3,3),(23194,3,4),(24389,3,5),(24097,3,6),(24619,3,7),(24317,3,8),(23799,3,9),(22961,3,10),(22165,3,11),(23485,3,12),(71624,3,43),(12100,4,4),(23294,4,5),(23505,4,6),(23233,4,7),(23126,4,8),(24277,4,9),(23275,4,10),(23519,4,11),(23667,4,12),(11722,5,5),(24116,5,6),(23756,5,7),(23501,5,8),(23605,5,9),(24096,5,10),(23970,5,11),(23948,5,12),(11621,6,6),(24016,6,7),(24170,6,8),(22670,6,9),(24039,6,10),(22963,6,11),(22338,6,12),(0x8a69f,6,24),(0x150784,6,45),(0x1041ef,6,51),(0x1a1f3d,6,58),(12084,7,7),(23756,7,8),(23170,7,9),(24546,7,10),(23128,7,11),(22918,7,12),(11761,8,8),(23657,8,9),(24132,8,10),(24022,8,11),(24016,8,12),(11723,9,9),(23488,9,10),(23732,9,11),(23102,9,12),(0x188b9f,9,54),(11952,10,10),(22294,10,11),(22850,10,12),(12213,11,11),(24620,11,12),(14338,11,35),(11877,12,12),(19930,13,43),(0x364ca,14,25),(0x35657,14,44),(0x5663c,14,46),(0xe6d09,14,48),(21179,16,43),(0x1a247,17,51),(0x24d26,18,51),(14527,19,43),(0x3e4f1,24,35),(27406,24,46),(0x2da82,24,48),(0xbf771,24,55),(4252,25,42),(41589,25,43),(0xab0c0,25,50),(0x35bc4,27,35),(0x729df,27,51),(0xf9a7d,29,35),(0x753f3,31,50),(0x2cbab,31,51),(25522,31,52),(0x21ab2,32,51),(7033,35,38),(57416,35,40),(11223,35,42),(0x194a4,35,44),(0x1e0c72,35,47),(79532,35,53),(0x1d007,35,54),(0x91a66,35,58),(34923,36,43),(482,40,43),(30784,42,47),(6670,42,51),(19130,42,52),(93966,42,56),(37780,43,48),(45280,43,51),(64737,43,52),(47767,43,56),(85143,43,57),(29520,43,58),(0x2a728,44,50),(0x1e841a,44,51),(0xf1e3a,44,57),(0x41aa78,45,48),(0x62a1d,45,53),(0x69165,46,47),(0x1cee04,46,52),(53526,46,56),(0x1217ed,47,50),(0x2fd4b2,47,57),(0x28ff87,48,52),(0x21afd,48,58),(0x107757,50,50),(0x3df22,50,51),(19435,50,56),(0xa30b2,51,53),(0xe1ab5,51,54),(0x3ae3f,52,52),(0xf0a69,52,53),(0xc48bc,53,54),(0xab369,53,58),(0x57eed,54,54),(0xc13a0,54,55),(0x55688,54,57),(0x4ab75,55,58),(0x12d6bf,56,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(370,![35,6,-40,-4,-37,23,-6,-2,23,-38,-25,34,22]),(344,![1,-28,-27,40,4,-21,11,-13,-21,14,19,27,19]),(262,![2,38,36,-7,15,-12,-21,-31,-12,18,-23,40,33]),(1497,![3,9,-29,-40,0,-9,35,13,-9,34,-11,-16,34])]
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
theorem conclusion : AffineWireTree.Solves t2709 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2709

namespace W113Vega13.C08.N2711
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2711
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2711.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0xc310f3a643580c0b7b7c,0x110010002111,[.raw 2 0x35f7fd5 6 0x13802013702]⟩,⟨2,0xa28506fee9515f2c0fde,0x210010001111,[.raw 2 0x3df7f55 8 0x138020139020c04]⟩,⟨2,0x6ea69e9df4caa2ed1ad0,0x1010010201111,[.raw 2 0x1df7f55 23 0x2932d082b032a281f28160a1528120a1002ac11013902]⟩,⟨2,0x67e58021f7b1f37248a9,0x201101110000,[.raw 2 0x3f5d5ff 8 0x139020138020c04]⟩,⟨2,0x13214f86770f573ac1ee,0x101101210000,[.raw 2 0x375ddff 23 0x1390202932d082b032a281f28160a1528120a1002ac11]⟩,⟨2,0x11444f625e859e135e05,0x1201101110000,[.raw 2 0x1f5d5ff 8 0x139020c04013802]⟩,⟨2,0x576deb8a7e4a0a121f2,0x1001101112000,[.raw 2 0x1f5d5ff 6 0x13702013802]⟩,⟨2,0x10ebc2a123d45a2beb4,0x110020001111,[.raw 2 0x35fff55 14 0x138020139013701360134012d0a]⟩,⟨2,0x39833453f8692db87ca1,0x1101201010011,[.raw 2 0x177ddf5 12 0x13a01370134020c08013202]⟩,⟨2,0x7ef5c41391b05f45ed5c,0x10110201100,[.raw 2 0x3dd7f5f 14 0x13202013a013701340223020c0a]⟩,⟨2,0x1878d90518396626c966,0x1011011000021,[.raw 2 0x1d75ffd 10 0x12e0201390138013006]⟩,⟨2,0x26000041cf3eeae5c977,0x101201010011,[.raw 2 0x377ddf5 12 0x13a01370134060132020c04]⟩,⟨2,0x1ca80288e2a0517f5d36,0x101101010021,[.raw 2 0x375ddfd 10 0x13a0137013406012d02]⟩,⟨2,0x7c57c798400aa49d7c9a,0x100100111120,[.raw 2 0x37df55f 10 0x1390138013006012e02]⟩,⟨2,0x52a3c688a401e02fe65a,0x1101001010211,[.raw 2 0x177ddf5 8 0x13a020c04013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2711.length) := [(0x61dd4e5c1d9fc6f53a94,3,38),(0x5c3157d87e34f6f32d9a,3,43),(0xc25661407a0955b5c7634,11,48),(0x4faf1f53aae79dd0cc714,12,48),(0x87277fa71900e9c98ac,13,43),(0x2a1aa2e550ade29004c7a,14,46),(0x11194de6a44d86deacebc,14,48),(0x954f45cfd6ac0ce9bc7a,14,51),(0x31e8b050eb43df3646a90,14,55),(0x1619c773688bfb6539f84,14,56),(0x1748652741f5b2b47ddb8,14,58),(0x191b5f95bc594f3a02ac,16,43),(0x6d5425160e0714bd4bda,16,48),(0xc2d4b2475966b5fde09c,17,17),(0xa005ffdae3c49f66d8c,17,51),(0x9dfd9de19f4e7896012,18,43),(0xb341a15a56909671737a,18,51),(0xd44f0fc34a09dc904800,19,52),(0xb81f7551dab5652a1c02,20,45),(0x733791e2c6a141b290bc,21,57),(0x59f1465bb4355e8b1e0,22,43),(0x39c1365c5304b08c46e2,22,51),(0xca84c080b7564e9ec284,24,32),(0x8983b878919064413f2e,24,45),(0x194ecd34ffb6bc075e7fc,24,46),(0x2175aa936f8a9ac1be2be,24,50),(0xc8b5c67b862ce3430e34,24,54),(0x1e62d734d39842d25ccc0,24,55),(0x1906a259725fd09d32504,24,58),(0x80c99133100c356f59e0,25,34),(0x869a15aa2ab4b10fbee,25,43),(0x9adf034738cead6fb52,25,45),(0x1bea94947d28e0c4491e0,25,58),(0xfdf0cfc5f22d6d4ab2a,26,43),(0x2254327633e64bd2924f8,27,35),(0xa9ec1da8ba85f5c1f2ae,27,45),(0x43e2212ceff651bf542c,27,56),(0x97cfba96f3624dbd4c8,31,35),(0x226802642e2dfc29641a,31,45),(0x1ad172c777dc47e24bfe2,31,51),(0x26170ff2aecbde696bcae,31,56),(0x2040d11c2546d96fd7a5c,32,51),(0x144a2d04f9eea298653c0,32,57),(0x19547bb360dc4fbd0e9de,34,48),(0x533abf66809aecf59e424,34,58),(0x18d1fe21931f8ce387028,35,39),(0x1f6e87c05939fe01ae9f8,35,50),(0xd5d964500747199ace7,38,50),(0x9dc795a622f4e1ec4b,38,51),(0x44297e36532bb771dd08,38,56),(0x2a3efae92c7a69d1bd572,39,45),(0x2e0b900e6ccca81c1f7,40,43),(0x1f69531a7e36eaef23e3,40,56),(0x338c2b5ee8be26bea1a6,42,52),(0x96ad09dbffdd769a90c,42,56),(0x8c3f933cb6b255bc075,42,58),(0x6c9c8034b4b840c3d0,43,44),(0x2de0cf3d38623597d8e,43,45),(0x1c8e227e412e4768feaf,43,51),(0x1aacb33d571780f69abd,43,52),(0x1f338dbd8927b4427c7,43,56),(0x2c445d0dd9a0ce94c617,46,46),(0x6083f61967755bcf912c,46,47),(0x68ac44437b88b90de0d5,46,52),(0x148ab59246cb0da7b9ddb,46,54),(0xe7032b0ca409fbe9092d,48,48),(0x2df53c1f8a289ee8aa3e9,48,52),(0xfd31acd4084559bc960f,50,50),(0x2ffe6adf20ac8a5caff1f,50,51),(0x3b8b9e08544161016a0ad,51,53),(0x4e57aabfba7f6fad8790d,51,54),(0xc7a731a2e4b3ec9862a5,52,52),(0x377bdbd9f99f1fe81e3cf,52,58),(0xe1689dffc4c5db7f3d4f,53,54),(0xd2cc243053f8d517823c,53,57),(0x8c6f5099f9048355a62b3,55,57),(0x34de8687396c04e5194af,58,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 4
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
theorem conclusion : AffineWireTree.Solves t2711 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2711

namespace W113Vega13.C08.N2712
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2712
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2712.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x2a77ff3287805fe59a295c,0x110010002111,[.raw 2 0x35f7fd5 6 0x13802013702]⟩,⟨2,0x3b3533f9805bbd979b5dd8,0x210010001111,[.raw 2 0x3df7f55 8 0x138020139020c04]⟩,⟨2,0x2a9b0a12fe3ef212ce21c8,0x1010010201111,[.raw 2 0x1df7f55 23 0x2932d082b032a281f28160a1528120a1002ac11013902]⟩,⟨2,0x7680719fb5f77bfd173fc,0x1201101110000,[.raw 2 0x1f5d5ff 8 0x139020c04013802]⟩,⟨2,0xa6555920abc0bd6467968,0x201101110000,[.raw 2 0x3f5d5ff 8 0x139020138020c04]⟩,⟨2,0x4a09934bec64c7c697448,0x101101210000,[.raw 2 0x375ddff 23 0x1390202932d082b032a281f28160a1528120a1002ac11]⟩,⟨2,0x18228155cc96523cd926c,0x110020001111,[.raw 2 0x35fff55 37 0x13802048d3a048d3902de3603c23301af2e0b2a0426461f01fa1901fa182817461109e219]⟩,⟨2,0x1e913aa487a75129fbbf98,0x100120111100,[.raw 2 0x37df55f 14 0x13a02390238013601300a012e02]⟩,⟨2,0x17f4a1e4638c46009d2ed4,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0x5938a5ca6d6d3fe396ebdc,0x1000120111100,[.raw 2 0x1fdf55f 14 0x13a01390138013601300a012f02]⟩,⟨2,0x140c99a385328aac24418,0x111021000011,[.raw 2 0x357dff5 14 0x12f02013a01390138013601300a]⟩,⟨2,0x3c79f7f4a3c793aa8a31c,0x1011021000011,[.raw 2 0x1d7dff5 14 0x12e02013a02390238013601300a]⟩,⟨2,0x4d003f5864254c3751e4,0x1001121110000,[.raw 2 0x1f5d5ff 37 0x48d3a048d3902de3603c23301af2e0b2a0426461f01fa1901fa182817461109e219013802]⟩,⟨2,0xc857cb2484a015d9b3140,0x1001010120101,[.raw 2 0x1f777dd 25 0xd2b072a012602ac230a1a78183c0e02c50f01380137013306]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2712.length) := [(0x2c285e87ce6fdb2500fc34,3,38),(0x46eac779397ae30e02b26,13,43),(0xcdbbcdc177092f6700868,14,25),(0xb21eaf9f85f7bc9aa78d8,14,31),(0x3cd2f81063a2f9dfb68e68,14,55),(0x5076b74114211f625eba98,14,56),(0x704810da966ceed13efaf0,15,48),(0x72b527acc1ceab962cefc4,15,56),(0x1bc5964ec8c1576b34aa4,16,43),(0x9f5446867bf9972b6b148c,16,48),(0x2df04cb5ff1033c9161138,17,17),(0x4b088c968d1f96858b26b4,17,51),(0xa6b8446d95fd3dc648dfe8,17,57),(0x1014ed0d1f4d30359a9fc,18,43),(0x333c5e5ee6c9d7ab0ed2b4,18,51),(0x249a2b3d1243b1f547968,19,43),(0xaeafdd816bdb76450c85f8,20,35),(0xbf350c921199bc9583e88,20,45),(0x12a2eadedc03a513a5e8dc,21,46),(0x216235f39359a2f87f2e18,21,52),(0x6986e6f6b49ac6306f8da8,22,45),(0x2ad876996bdaafec967490,22,51),(0x1fc407c2cecab44a182bd0,22,54),(0xfdfbaf170a3058ac25314,23,45),(0x143d4b2e81d7123baa13f8,24,32),(0xbe006408d83893984a497c,24,48),(0xe367f8f41407f84f3b468c,24,50),(0x52c387ce67963c93d8239c,24,55),(0x3817e56a8c799ec2b9364,25,43),(0x4d614106b79d9d52ec9b28,25,46),(0xdba07d61b3783b3b441bc,25,48),(0x6c85c4db1dbc8c4c026cd8,25,50),(0x948099e2568cf560a6e1c,25,53),(0x24460a86a787742acec7a,26,43),(0x13196eed8d7cf2191f513c,26,45),(0x21ebe0b0d78535d01bcd60,27,45),(0x1705f91b9971450e5ca410,27,48),(0x334b8b0861c149c99cc9d8,27,50),(0x3dfad21516071d43041828,28,58),(0xa679ea447011daf887dd50,29,35),(0x2b9627d1e37989ac6437c,29,45),(0x455d8de2c3ed5547f711a4,29,50),(0x23fc06514870366f3937c8,30,48),(0xb9f7e9e8320aa290057b4,30,50),(0x668915f642db00d6c94398,31,50),(0x2c956e10e0285983c0689c,31,51),(0x3c042e563a4b7a022f1ea0,31,52),(0x55ac7cc551e043de9d6a14,32,51),(0x2d1ae5a4510025fe4c31b8,32,58),(0x9dec0afa5a2d37554e11c,33,52),(0x48686f4d66b20b855dd24,35,38),(0x88e9770a1c90cc0426608,35,40),(0xc03c4f7667169f0cb674c,35,42),(0xb32ffb1328c821fbc70ce,38,55),(0x9ffcf03d1caab9d9faf9e,38,58),(0x64e3f1153e5cea8ff01252,39,50),(0x961ff2c261842b1005ce,40,43),(0x692dfc5bd15277c61c8da,40,56),(0x866a26a13ba96fdf90f5a,41,48),(0x62dd0f168728d9374ec34,42,48),(0x6256b7e9498eb3778370e,42,52),(0x1f461b7e8f7f0a8ea5202,42,56),(0x5c6c8220957789dc4d344,42,57),(0x372afb04d1addfc6afd3,43,43),(0x1715a2f747b34a5fffe2ed,43,44),(0x1c8f66c6190b45197be12e,43,48),(0x63782da9351745ab0b86b,43,51),(0xe83b1074caf973f79915a,43,52),(0x1546e5f3f420be5ebebdb7,43,58),(0x99a0f5a8c9a2b899d20f40,44,58),(0x1187c613394a1cde27e14fc,45,46),(0x1c83cd9c91c08c49171d1c,47,50),(0x16af21433781fb59fcb978c,48,51),(0x2f8ca5eb0402a8ce24fce6,48,57),(0x900ebbb5a7bd786b9471c8,50,51),(0x5c088cb543f29fb18b6e82,51,53),(0x1fce6ce110a6ef2ebd5cc0,52,53),(0x2bc76d50bd275fc29a2c4a,53,58)]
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
theorem conclusion : AffineWireTree.Solves t2712 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2712

namespace W113Vega13.C08.N2715
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2715
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2715.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 5 → CachedRows.Data := ![⟨2,0x640d5,0x102101111000,[.raw 2 0x37dd57f 8 0x12c02013a020c04]⟩,⟨2,0x4e3d9,0x110210001111,[.raw 2 0x35f7f55 32 0xf3a0a391e35143405330a31022b221f041a0a1812101e0b1e0301821b013802]⟩,⟨2,65371,0x1012010000111,[.raw 2 0x1df7fd5 8 0x13a020c04012c02]⟩,⟨2,51108,0x111011000021,[.raw 2 0x3575ffd 6 0x12f02013002]⟩,⟨2,0x25694,0x1121001010011,[.raw 2 0x177ddf5 27 0x19390f352833282e0f2d022b282302121411040e0a033717013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2715.length) := [(4717,0,0),(8361,0,1),(6449,0,2),(8215,0,3),(7149,0,4),(8237,0,5),(7448,0,6),(8898,0,7),(8783,0,8),(7477,0,9),(8395,0,10),(9254,0,11),(8686,0,12),(3975,1,1),(7392,1,2),(7958,1,3),(7636,1,4),(8490,1,5),(7621,1,6),(8033,1,7),(8614,1,8),(8144,1,9),(8604,1,10),(8025,1,11),(8325,1,12),(4462,2,2),(7454,2,3),(8804,2,4),(8871,2,5),(8301,2,6),(6885,2,7),(8228,2,8),(9365,2,9),(8770,2,10),(6147,2,11),(7965,2,12),(0x15af58,3,3),(7628,3,4),(8535,3,5),(7647,3,6),(7970,3,7),(8617,3,8),(8222,3,9),(8635,3,10),(0x11b6fa6,3,11),(8309,3,12),(0x11e2f5,3,24),(0x22a2c,3,30),(0x47073,3,31),(0x7929f,3,36),(0x24751c,3,44),(9435,3,48),(0x110c8c,3,49),(0x28424f,3,52),(4692,4,4),(8523,4,5),(8569,4,6),(7328,4,7),(7993,4,8),(9064,4,9),(8255,4,10),(6736,4,11),(8019,4,12),(3952,5,5),(8615,5,6),(8419,5,7),(7873,5,8),(8120,5,9),(7839,5,10),(8516,5,11),(8074,5,12),(4007,6,6),(7336,6,7),(8307,6,8),(8813,6,9),(8573,6,10),(6920,6,11),(8042,6,12),(0x5de098,6,45),(4124,7,7),(8740,7,8),(7830,7,9),(8631,7,10),(8416,7,11),(8417,7,12),(4048,8,8),(7749,8,9),(7913,8,10),(9066,8,11),(8224,8,12),(4335,9,9),(7930,9,10),(7569,9,11),(7927,9,12),(3929,10,10),(8845,10,11),(8134,10,12),(4341,11,11),(8553,11,12),(0x11adac,11,31),(0x25fb20,11,48),(4112,12,12),(0x5e239,12,25),(34871,13,43),(0x1f56f,13,51),(87751,14,25),(0xb42c7,14,51),(0x55169,14,54),(0xa2d0d,14,58),(4423,15,43),(0x34bdb,15,51),(11542,16,43),(0x58490,17,51),(0x4d793,18,51),(0x56bbb,19,51),(12123,22,43),(3669,23,43),(24715,24,31),(47662,24,33),(0x8a1bd,24,35),(0x39472,24,36),(0x44f31,24,46),(0x4f1b2,24,48),(32711,24,51),(93433,24,53),(13441,25,43),(75472,25,50),(0x3ec6c,25,53),(0x1f25f,25,57),(0x799fa,25,58),(12360,26,43),(63225,27,51),(15555,28,43),(6604,30,43),(10336,31,43),(39396,31,47),(0x7ee34,31,51),(0xeb285,31,52),(42425,31,54),(0x2ff75,31,58),(0x17f6cf,35,36),(0x141d4a,35,48),(0x3420d,35,50),(0x3a61b8,35,52),(0x152ea4,35,53),(0x1bbd3a,35,57),(0x1f98b9,35,58),(0x20ab0b,36,58),(53129,43,45),(8876,43,51),(18106,43,52),(0x6aec8,44,50),(0x170398,45,45),(0x51e10,45,48),(0x63907,45,50),(0x26cfb,45,54),(0x3d521,45,55),(0x222150,45,58),(0x51bba,46,57),(0x5f5c2,46,58),(0x2870b,47,48),(0x6de0f,48,49),(0x130c92,48,52),(0xf3a10,50,52),(55386,51,51),(0x71ca7,51,52),(0x6e376,51,53),(12152,52,55),(0xa5820,52,58),(93966,54,58),(0xb9fe9,58,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(525,![10,25,40,27,17,-24,31,26,-22,-12,-28,38,-4]),(0x3bdbf,![0,2,0,-2,0,0,-1,-2,-2,1,0,1,4]),(79782,![4,1,-4,1,-3,0,-2,2,1,-2,0,4,1]),(417,![38,10,-40,7,-34,-4,-20,23,13,-25,3,37,10])]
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
theorem conclusion : AffineWireTree.Solves t2715 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2715

namespace W113Vega13.C08.N2717
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2717
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2717.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x9916373103965d448eca36e0,0x11012000011,[.raw 2 0x3d77ff5 8 0x13b02013a020204]⟩,⟨2,0x25ade3f4cf2f1a3744a8f2510,0x21011000011,[.raw 2 0x3f75ff5 29 0x13b022339053805350f320f30052d012b102008110210020f280c2d19]⟩,⟨2,0x4a5231bdd0ae64122f818a70,0x1100102111100,[.raw 2 0x17df55f 8 0x13a020204013b02]⟩,⟨2,0x5427d51f697fa46a5c3ff3d0,0x1120100111100,[.raw 2 0x17df55f 29 0x2339053805350f320f30052d012b102008110210020f280c2d19013b02]⟩,⟨2,0x18640e078d4871567998b7c0,0x101101211000,[.raw 2 0x375dd7f 11 0x12c02192d012b012a1907]⟩,⟨2,0xd6b960606e8640a57534e4e0,0x1001201110000,[.raw 2 0x1f7d5ff 30 0x138020a392d35233405330a311e2d022b281f041a101806103c0b019119]⟩,⟨2,0x6bba65d17c32050df55fc4e0,0x1100101211000,[.raw 2 0x17ddd7f 10 0x13a02013b0222020206]⟩,⟨2,0xd7fbbe7d02620cd035d62a0,0x20101111100,[.raw 2 0x3fdd55f 31 0x283b0f381937143628322830142e012b082132200616021502147d1b013902]⟩,⟨2,0xeae4f4ae6a03813609c2e1a0,0x110210001111,[.raw 2 0x35f7f55 30 0xa392d35233405330a311e2d022b281f041a101806103c0b019119013802]⟩,⟨2,0x1d8d95a254d0da54959c870,0x1010010200111,[.raw 2 0x1df7fd5 11 0x192d012b012a1907012c02]⟩,⟨2,0x209f85a43d1dee810ad3ef0,0x1121010000011,[.raw 2 0x1777ff5 31 0x13902283b0f381937143628322830142e012b082132200616021502147d1b]⟩,⟨2,0x361bbacb74c81e3ec9b2b1b0,0x1001010120101,[.raw 2 0x1f777dd 23 0xd2b072a012602ac230a1a78183c0e02c50f0133020304]⟩,⟨2,0x954b2f82923390bc88c49fe0,0x1121001010011,[.raw 2 0x177ddf5 29 0x53a3c391e354b335a2e192d042b5a2304212c11040e0a037319013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2717.length) := [(0x3a2a954554d3cc54d6b361c20,11,31),(0x14fa6f3063bc12886206b1900,11,53),(0x28e2bc1c049ce55a3324e080,13,43),(0x1ca5be6dd58a15f14c8a97f0,14,14),(0x1ba25b3260734b29828acac60,14,45),(0x14754f5e5522c2883878042e0,14,51),(0x155b0df68bae728d8f1f7f0a0,14,53),(0x58fd432875686ae08835c348,16,43),(0x77818f8aa8225a9f8c5d425d8,16,45),(0x85a9e21e2312be9665df2a1c,17,48),(0x29401e57599ff1ba1600f8ad0,17,58),(0xe752eb6ba759f9bc37b116d0,18,48),(0xa98ba793dfd2d865da831760,18,51),(0xdbdcf18056f2ada25c2fb360,19,48),(0x16e6d025de0aee60bda3515e0,19,51),(0x30be40dc716dbe02873e94e0,20,35),(0x7756b9f20f57c125f8059b6c,21,48),(0x115c146d6c814536fa9d9cd60,24,26),(0x41258e3b73196a84927d2880,24,31),(0x3b6d1710ddcdf3463b1ed1c40,24,35),(0x182500c45d0201d367040ed70,24,52),(0x1ffc902fc39918cc001d15aa0,24,59),(0x41e14203bb1b7e74c5f5f8870,25,53),(0x2678d9e7902c96216b5010910,25,57),(0xf5ae0d807adbb91d4235c860,26,26),(0x2ce383a0fc169c568487fa230,26,47),(0x1cad765425dad0f7eea46c750,26,52),(0x1be4eabc054235a17d892130,26,59),(0x3d02365cb20f190896ab400,30,43),(0x7588c9c50df506caa6fe9fe0,30,52),(0x26e23e6d57965a699658dca0,31,35),(0x257474d91a9209f3c19c4de0,31,43),(0xaad9fbddcae01f47e89eb20,31,45),(0x374cd753845ca4ebfdf328a20,31,49),(0x3076792896923dc51f22f6da0,31,51),(0x5042f584ac04ce3d9343280f0,31,53),(0xe36a2f8392331348dc73c40,32,43),(0x16e232558e9c17486cd3ef420,32,45),(0xef3163f3f1cf13ff10945220,32,48),(0x39fecc39d52bfb263eb0581b0,32,58),(0x5bd0e30149530b47db77f3400,33,35),(0x38faaff26b7e3782d061810,33,43),(0x10716ee0dd6478cd229847ae0,33,48),(0xb4a7a6f7b8042403b619b960,33,51),(0xa5141a2e91aeb903488f5b0,35,40),(0x701577a72ce78837f3cb50e0,35,42),(0x42ce7fd52a56dab3dce791700,35,50),(0x19eebe0729d474bc9d83e1460,35,53),(0xe8242d18c1b3b4d523e07d90,35,56),(0x7d428a5bcbb8550544e98310,36,45),(0x41b20b5360a3bb2d39647350,38,48),(0x44f8eb9ed490542e2de53fa4e,39,52),(0x2353b6c68f2f01099dfd638,40,43),(0xd32d36cc2fade7eeeed4a8,41,43),(0x214dca2127bc22ce4b95848,42,43),(0x23da6bba08bb9ad3408ba362,42,48),(0x647bb1b2812f696383a9f3b,43,43),(0x896bc5d1e0f91c70acae9c32,43,45),(0x6f1f323b4fa845c4502174d0,43,58),(0x1b3e3e03c67bc7550bb4ccb14,44,44),(0x1c11b140aee3b5620278a0f70,44,47),(0x1f06b239ab845af0c0023738,44,52),(0x9883fc1537069fbbf711b70f,45,45),(0x7de0251826f267753cbf66d40,45,58),(0x59eb8afa7af77de4c127c868,46,51),(0x3f021133d979543a7a9594544,47,47),(0x7e0ebcbb24cc7261edcb98232,49,52),(0x9b3664e27347025b7ffaab58,50,50),(0xa9b0745b9e5fb7f7068e6d8,51,53),(0x17e38c213bd300f2eb1377f98,51,57),(0x7ac5da26f99bae956f1cd371,52,52),(0x27a63f898833ac031562ad920,52,53),(0x1a629084df83b67a9b3621c08,53,54),(0x2a8a9328dafc521a812ca2ed8,53,58),(0xc6349fd764d1a73aee4b38f8,54,57),(0x3d6ad8845569fb9bff8aac68,55,58),(0x22d96554c13f58fe1f8ed4178,57,57),(0x9abcf728120ea3bed96798ab8,57,58),(0x50ef297a824dc8d51a97ac405,59,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t2717 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2717

namespace W113Vega13.C08.N2718
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2718
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2718.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x1075f81b,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13b02012f02]⟩,⟨2,0x668559b,0x2100100111100,[.raw 2 0x37df55f 6 0x13b02012e02]⟩,⟨2,0x1c0ae75,0x101101211000,[.raw 2 0x375dd7f 11 0x12c02192d012b012a1907]⟩,⟨2,0x444cab3,0x211011000011,[.raw 2 0x3d75ff5 6 0x12f02013b02]⟩,⟨2,0x7a5109,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12e02013b02]⟩,⟨2,0xcf59d06,0x110210001111,[.raw 2 0x35f7f55 27 0xf3b14391e3519340a3314310f2d012b201f081a08186e17013802]⟩,⟨2,0x54347cf,0x1010010200111,[.raw 2 0x1df7fd5 11 0x192d012b012a1907012c02]⟩,⟨2,0x41ba540,0x1001010120101,[.raw 2 0x1f777dd 23 0xd2b072a012602ac230a1a78183c0e02c50f0133020304]⟩,⟨2,0x7e82804,0x1121001010011,[.raw 2 0x177ddf5 29 0x53a3c391e354b335a2e192d042b5a2304212c11040e0a037319013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2718.length) := [(0xf4f2d,0,0),(0x1e98da,0,1),(0x1e9775,0,2),(0x1e9ba6,0,3),(0x1e9a53,0,4),(0x1e9849,0,5),(0x1e9931,0,6),(0x1e9d99,0,7),(0x1e97e5,0,8),(0x1e9b20,0,9),(0x1e9878,0,10),(0x1e9bce,0,11),(0x1e9e2e,0,12),(0xf500b,1,1),(0x1e95a3,1,2),(0x1e99ea,1,3),(0x1e9771,1,4),(0x1e96d3,1,5),(0x1e9703,1,6),(0x1ea0f7,1,7),(0x1e976f,1,8),(0x1ea12c,1,9),(0x1e958e,1,10),(0x1e9c90,1,11),(0x1ea1a0,1,12),(0x34c8646,1,43),(0xf4f28,2,2),(0x1e9866,2,3),(0x1e95c0,2,4),(0x1e9d81,2,5),(0x1e97ce,2,6),(0x1e9df0,2,7),(0x1e9b67,2,8),(0x1e94b1,2,9),(0x1e9553,2,10),(0x1e9f11,2,11),(0x1e9df1,2,12),(0xceb26d80,2,52),(0xf4e2e,3,3),(0x1e999c,3,4),(0x1e97b0,3,5),(0x1e9b05,3,6),(0x1e9b8a,3,7),(0x1e9796,3,8),(0x1e9acf,3,9),(0x1e9a3c,3,10),(0x108b96b38,3,11),(0x1e98f7,3,12),(0x903619f,3,24),(0x29a843bd,3,35),(0x7db2a00,3,38),(0x23b2b18,3,40),(0x7e5beef,3,43),(0x8d3f990,3,44),(0x460f9f90,3,49),(0x75938115,3,52),(0x3630a79d,3,54),(0x18176841,3,56),(0xd39f9c9,3,57),(0xc92ffb,3,58),(0xf4e41,4,4),(0x1e9a6f,4,5),(0x1e9b0e,4,6),(0x1e9924,4,7),(0x1e9a75,4,8),(0x1e9b89,4,9),(0x1e9b45,4,10),(0x1e99b9,4,11),(0x1e9991,4,12),(0xf4e38,5,5),(0x1e9a4c,5,6),(0x1e96b1,5,7),(0x1e9c87,5,8),(0x1e9487,5,9),(0x1e9999,5,10),(0x1e9ac7,5,11),(0x1e973e,5,12),(0xf4df3,6,6),(0x1e9748,6,7),(0x1e9982,6,8),(0x1e9b65,6,9),(0x1e9c5b,6,10),(0x1e97db,6,11),(0x1e9611,6,12),(0xf4cfb,7,7),(0x1e9701,7,8),(0x1e9af7,7,9),(0x1e995f,7,10),(0x1e96d9,7,11),(0x1e9d6b,7,12),(0xf5012,8,8),(0x1e96d5,8,9),(0x1e9b9f,8,10),(0x1e9631,8,11),(0x1e9126,8,12),(0xf5319,9,9),(0x1e9a2a,9,10),(0x1e92ac,9,11),(0x1e9ad2,9,12),(0xf4d91,10,10),(0x1e9bb2,10,11),(0x1e94ca,10,12),(0xf4e55,11,11),(0x1e9af6,11,12),(0xf531d,12,12),(0x265859b4,12,48),(0x149b7a,13,43),(0x26169b,14,48),(0x4d83b5d,14,51),(0x769408d,18,45),(0xd1b35cd,18,51),(0x8deb88a,22,45),(0x29bb7ab5,24,35),(0x2a8dd050,24,46),(0xa08183d,24,52),(0x1a1b743,25,43),(0x1be5e100,25,45),(0x1b3b7bee,25,53),(0x2eb46ea2,31,45),(0x1b9482a2,31,47),(0x115069,31,51),(0x18b0054c,31,53),(0x192c3282,32,48),(0x850cd8,33,43),(0x5af15b67,35,36),(0x5243d307,35,45),(0x5f1ecb1b,35,46),(0x48f6a5af,35,48),(0x6b3f44c5,35,50),(0x457d4b51,35,51),(0x4a1d14cf,35,54),(0x1880bba,35,57),(0x585b4eb0,35,59),(0x2448fb,40,43),(0x1298cac,43,45),(0x3af4aae,43,46),(0x1c095c4,43,47),(0x7c8845,43,51),(0x4db50f8,43,52),(0x455058f,43,57),(0x30951c9,43,58),(0x6d5e9e64,45,46),(0x7cf4214,45,47),(0x4874630,45,50),(0x4ae1116c,45,52),(0x19927cb4,45,53),(0x2e9de7aa,46,51),(0x3db5e128,47,47),(0xb3e7ce1,47,51),(0x2e6fabea,47,52),(0x3e7df052,48,50),(0x431bc7c5,48,57),(0x22269aae,48,58),(0x585b81a9,48,59),(0x175cfe68,50,52),(0x2dbfa62f,51,52),(0x7cf5f5e,51,58),(0x29e5aac5,52,53),(0x21576e6,53,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x108d1a,![24,22,31,-1,-15,-4,-19,26,-25,11,-19,-27,40]),(0x24d97,![22,-6,-29,40,-10,-28,22,29,-28,19,11,19,-6]),(0x119b5b,![15,40,-3,0,-5,-21,-11,26,10,6,-16,7,-4]),(0x37954de,![0,1,1,0,0,-1,3,1,0,1,0,-4,-1]),(0x93c6f8c,![0,3,-1,0,1,-1,2,-3,-4,4,0,1,4]),(28726,![1,29,-9,0,11,-5,16,-35,-36,38,-1,8,40]),(0x34b42,![5,-4,22,0,-2,10,-16,-3,-24,-40,-10,39,40]),(0x2bf4b,![3,33,-31,0,6,-18,-15,18,-31,39,-4,0,40]),(87017,![7,20,33,0,-6,12,-13,-12,-13,-1,10,-40,7]),(0xdc978,![16,21,-2,0,-11,-20,18,40,9,9,-5,-14,-36]),(0xf50c6,![12,-5,11,0,-15,6,-24,13,12,-40,5,24,-12]),(0xaa4cc,![22,37,25,0,-14,-4,-27,12,-40,0,11,-22,33]),(70565,![1,-25,-34,0,-4,6,-16,40,-16,15,-15,14,19])]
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
theorem conclusion : AffineWireTree.Solves t2718 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2718

namespace W113Vega13.C08.N2720
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2720
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2720.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x48857,0x100102111100,[.raw 2 0x37df55f 8 0x139020b04012e02]⟩,⟨2,43710,0x1000102111100,[.raw 2 0x1fdf55f 8 0x139020c04012f02]⟩,⟨2,0x3d09e,0x111012000011,[.raw 2 0x3577ff5 8 0x12f020139020c04]⟩,⟨2,58585,0x101101211000,[.raw 2 0x375dd7f 11 0x12c02192d012b012a1907]⟩,⟨2,0x1cf28,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,58228,0x1010010200111,[.raw 2 0x1df7fd5 11 0x192d012b012a1907012c02]⟩,⟨2,0x29c90,0x110210001111,[.raw 2 0x35f7f55 32 0x53a32352d3405330a31232d022b261f041a10180610020e3c0b01961b013802]⟩,⟨2,2696,0x101121010001,[.raw 2 0x375ddfd 10 0x1360134012c06012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2720.length) := [(1766,0,0),(4563,0,1),(4514,0,2),(3102,0,3),(3317,0,4),(3513,0,5),(3717,0,6),(3711,0,7),(3607,0,8),(3857,0,9),(3377,0,10),(3211,0,11),(3436,0,12),(1345,1,1),(4479,1,2),(2987,1,3),(3706,1,4),(3796,1,5),(3060,1,6),(2080,1,7),(3968,1,8),(3356,1,9),(4374,1,10),(3992,1,11),(4167,1,12),(2214,2,2),(2453,2,3),(3807,2,4),(3581,2,5),(4199,2,6),(3703,2,7),(3551,2,8),(4027,2,9),(3071,2,10),(2515,2,11),(3096,2,12),(2417,3,3),(4014,3,4),(3575,3,5),(3999,3,6),(4322,3,7),(3597,3,8),(3612,3,9),(4255,3,10),(0xca35ab,3,11),(3745,3,12),(0x11e27b,3,24),(0x293c49,3,35),(0x1d54f,3,43),(0x1ff739,3,45),(0x1f8e45,3,51),(0x3394ce,3,54),(0x32a12e,3,57),(0x21598,3,58),(1757,4,4),(3448,4,5),(3412,4,6),(3560,4,7),(3578,4,8),(3470,4,9),(4070,4,10),(3984,4,11),(3847,4,12),(2286,5,5),(2920,5,6),(3816,5,7),(4360,5,8),(4166,5,9),(3054,5,10),(3676,5,11),(3979,5,12),(2351,6,6),(3000,6,7),(3214,6,8),(3086,6,9),(5216,6,10),(4280,6,11),(3903,6,12),(1166,7,7),(3982,7,8),(3048,7,9),(4996,7,10),(5150,7,11),(4677,7,12),(2078,8,8),(4108,8,9),(3014,8,10),(3618,8,11),(3789,8,12),(1819,9,9),(3726,9,10),(4258,9,11),(4209,9,12),(1735,10,10),(3342,10,11),(3001,10,12),(1358,11,11),(3063,11,12),(0x16c2f1,11,53),(0x1d09d0,11,57),(1668,12,12),(0x2f8dd5,12,51),(9557,13,43),(0xabcc2,13,52),(21096,14,35),(0x1f8bb,14,52),(10672,16,43),(0x71de3,17,48),(0x570f2,17,57),(4558,19,43),(0x896a9,20,45),(0xd5dfc,24,35),(25836,24,45),(0x5d5c3,24,46),(0x3cd3a,24,52),(19647,24,53),(33447,25,43),(30218,25,51),(0x544cd,26,45),(0x7bf60,26,52),(8555,28,43),(7277,30,43),(0x8833a,31,35),(1665,31,43),(0x19f8c,31,51),(0x5432b,31,52),(48081,32,48),(0x6dd56,32,57),(2978,33,43),(0x7bcc6,33,52),(86080,34,43),(0x21215a,34,45),(0x34942a,34,57),(0x584dd,35,47),(0x35171,35,50),(0x2aa902,35,51),(0xbf587,35,53),(0x439bd,35,54),(0x19d863,36,51),(29813,38,57),(0x4873c,39,45),(898,40,43),(45785,43,45),(9918,43,52),(68774,45,45),(0x285ff,45,47),(33713,45,51),(0x68959,45,52),(0x56d08,45,53),(0xdff50,46,51),(0x2783b,46,58),(0xc13da,47,52),(0xac193,48,49),(0x3269d,48,50),(0x32afe,48,51),(0xa2132,48,53),(0x5220b,49,52),(0x5dff8,49,57),(0x1549d0,50,52),(0x6e7b3,51,51),(0x4a42a,51,58),(0x125399,52,53),(93688,52,58),(0x1b0f33,53,57),(0xf9165,53,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(45905,![1,-4,-3,1,-1,3,0,-3,0,-4,1,4,4]),(2038,![11,0,25,8,-1,-2,-4,-27,-4,-20,1,40,16]),(58053,![1,3,4,-4,-1,0,1,-1,0,1,-2,-2,-1]),(218,![14,33,40,-35,-13,-1,13,-7,-2,7,-17,-18,-9]),(540,![1,-4,-3,-10,-4,28,-40,-7,23,12,-20,0,11]),(145,![1,-40,0,6,-5,7,-28,-34,12,-10,30,22,22]),(33252,![1,1,2,0,0,2,-1,-1,-2,0,-1,4,-2]),(55690,![0,0,1,0,0,2,-3,-4,1,-1,0,4,2])]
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
theorem conclusion : AffineWireTree.Solves t2720 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2720

namespace W113Vega13.C08.N2721
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2721
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2721.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x243c1,0x121011000011,[.raw 2 0x3775ff5 15 0x12f02193a012b0126320c3203190b]⟩,⟨2,0x23482,0x101101211000,[.raw 2 0x375dd7f 11 0x12c02192d012b012a1907]⟩,⟨2,0x26235,0x111012000011,[.raw 2 0x3577ff5 8 0x12f020139020c04]⟩,⟨2,37472,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12e020139020b04]⟩,⟨2,0x2320c,0x110210000111,[.raw 2 0x35f7fd5 23 0x143a1434012b081f021b08180210080e280b2d13013702]⟩,⟨2,41940,0x110210001111,[.raw 2 0x35f7f55 23 0x14350f34052f0f2d012b101f081804101e0b3c13013802]⟩,⟨2,0x411b2,0x100102111100,[.raw 2 0x37df55f 8 0x139020b04012e02]⟩,⟨2,60886,0x1001201110000,[.raw 2 0x1f7d5ff 23 0x1380214350f34052f0f2d012b101f081804101e0b3c13]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2721.length) := [(11327,0,0),(23903,0,1),(24567,0,2),(24324,0,3),(22480,0,4),(24383,0,5),(24150,0,6),(24260,0,7),(24269,0,8),(24232,0,9),(24039,0,10),(24668,0,11),(24262,0,12),(11761,1,1),(23492,1,2),(23787,1,3),(23917,1,4),(24008,1,5),(23927,1,6),(23385,1,7),(23772,1,8),(23387,1,9),(24020,1,10),(23941,1,11),(24057,1,12),(12570,2,2),(23781,2,3),(23565,2,4),(23988,2,5),(23429,2,6),(23097,2,7),(23428,2,8),(23237,2,9),(23576,2,10),(25321,2,11),(23999,2,12),(0x16d0d5,2,52),(11839,3,3),(24293,3,4),(23655,3,5),(23649,3,6),(23644,3,7),(23662,3,8),(23693,3,9),(23658,3,10),(0x1172524,3,11),(23653,3,12),(0x7a9e6,3,15),(77375,3,17),(40174,3,19),(0x4231b,3,25),(0xbc5b6f,3,35),(27847,3,43),(0x2e8b56,3,48),(0xc8c5c,3,51),(0x2fa4c1,3,54),(0x850990,3,57),(11301,4,4),(24457,4,5),(24430,4,6),(24240,4,7),(24325,4,8),(24102,4,9),(24443,4,10),(24142,4,11),(24360,4,12),(0x798a6,4,52),(11718,5,5),(23575,5,6),(23861,5,7),(23626,5,8),(23939,5,9),(23476,5,10),(23481,5,11),(23395,5,12),(11998,6,6),(23582,6,7),(23529,6,8),(23536,6,9),(23967,6,10),(23488,6,11),(23524,6,12),(11816,7,7),(23929,7,8),(23640,7,9),(23753,7,10),(23464,7,11),(24064,7,12),(11941,8,8),(23947,8,9),(23568,8,10),(23223,8,11),(23717,8,12),(11801,9,9),(23749,9,10),(23584,9,11),(24152,9,12),(11928,10,10),(23367,10,11),(23403,10,12),(0x6384e7,11,11),(0x3d061a,11,12),(33393,11,43),(0x320eb,11,45),(0x223a82,11,48),(0x620517,11,57),(0x4868d8,11,58),(11715,12,12),(0x1373ec,12,45),(0x1cf9dc,12,48),(0x388dd1,12,51),(0x134b7e,12,58),(12036,14,25),(0x8e284,14,35),(60327,14,48),(76130,15,52),(49131,16,43),(49589,18,45),(36524,18,51),(0x72d5b,20,52),(0x7ef04,22,45),(16183,23,43),(0x2b462,24,25),(0xd5d1e,24,35),(0xa1d4e,24,45),(0x81125,24,46),(91498,24,50),(45476,24,52),(0x5e688,24,57),(0x230c4,24,58),(30247,25,43),(0x5477b,25,47),(70807,25,51),(0x2a826,25,54),(0xa1079,25,58),(3457,26,43),(0x4744d,26,47),(27269,30,43),(0x6d468,33,52),(23946,34,43),(0x5a90b,34,45),(0x65106,34,57),(0x74d47,35,48),(0x18c47b,35,51),(0x327a11,35,58),(0x119f0d,36,51),(73854,38,57),(0x29b09,39,52),(1142,40,43),(4458,43,43),(11695,43,44),(12689,43,49),(10630,43,52),(0x90ff1,45,50),(0x2a8e6d,45,52),(0x7be8c,45,53),(0x8d27f,46,51),(0x47da6,47,47),(0x21e82a,47,52),(0x98aa5,48,49),(0x77b18,48,53),(0x629bc,48,58),(0x11c697,50,52),(0x6af61,51,52),(0x126080,52,53),(0x12436d,53,57),(0xc6cd7,54,58),(0x3d56d6,57,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(680,![7,-39,-34,0,-14,30,-2,-30,7,-35,18,23,40]),(1351,![14,-1,40,0,-6,0,-7,-11,-11,-8,-8,36,-2]),(1570,![15,-19,5,0,-13,7,-40,21,26,24,-31,-7,21])]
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
theorem conclusion : AffineWireTree.Solves t2721 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2721

namespace W113Vega13.C08.N2722
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2722
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2722.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x48e81dc4c37cbb08aa99ec8,0x210010000111,[.raw 2 0x3df7fd5 8 0x13702012c020c04]⟩,⟨2,0x3c55fa2cceee883f0734f4,0x1210010000111,[.raw 2 0x1df7fd5 8 0x137020c04012c02]⟩,⟨2,0x343f05c00848438cc5089d4,0x1010010200111,[.raw 2 0x1df7fd5 11 0x192d012b012a1907012c02]⟩,⟨2,0x3b5f8a3117494917044d5d8,0x100100111120,[.raw 2 0x37df55f 10 0x1370130012c06012e02]⟩,⟨2,0x3580d71345edff7e768e260,0x110010000121,[.raw 2 0x35f7fdd 10 0x137020130012e012c06]⟩,⟨2,0x1765f736fc458a10c64fc60,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0xd919974b4194416c9db080,0x1001101111020,[.raw 2 0x1f5d57f 10 0x130012e012c06013702]⟩,⟨2,0x6d29c6ec2269ca0a6c61a0,0x1000100121110,[.raw 2 0x1fdf757 11 0x13002192f012b01261907]⟩,⟨2,0x5a345c8a9ed8c27b468310,0x110101020010,[.raw 2 0x35ddff7 32 0x133027d370293360196310b2b062601fa23781a64186e166e1201fa0306b917]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2722.length) := [(0x2446e49661beb297a977ea8,3,15),(0x7e615d3131a01b7711f1278,3,33),(0x3685c99d62f5e28e17d8a0,3,40),(0x61de0d19b7389ec8f6e1b4,3,41),(0xdda9a81ae72f5ad8935ff0,3,42),(0x34468f75bbb48d6c3b1f340,14,46),(0x30d79064e1fa4ebc8efe042,15,48),(0xa3c48212b58300805688006,16,48),(0x22c536ea76778ac610bbce4,16,53),(0x6a05adadc7a978c8a85bb28,17,44),(0x1bc24250bf169351f5a753c,17,48),(0x3ceb1b67990ed940f193f4,17,51),(0x2d16d99c85af4cbbeec3510,18,18),(0x653ec6457b5ec589afd6b4,18,43),(0x12d3bc9d5cad139a001e8dc,18,48),(0x1060c8c48971e5ed37bfce4,18,52),(0xc24f490fdb29750b0113e20,20,35),(0x38f0d9877257c5728a77dc8,20,45),(0x2050e6ceef2ab51d41b4b50,20,55),(0x821f5753737dffa692548,21,25),(0x71a298ba545bd4b41d7dec,21,51),(0x28b44d900bcc1120b9ab40,21,52),(0x2d75bd141869fadef6355b8,22,45),(0x2c56ae9cd800c2e00123e74,22,52),(0x505b5f0f499f5003b25790,24,26),(0x146482b1d673a3ea1c1cad8,24,29),(0x23da6421b1df557ea222fc0,24,32),(0x11dfc95d783d5ff59867960,24,33),(0x8b34f22dac2e2b5e671dd20,24,39),(0x2ab6a744cdaf79eb9ff2090,24,44),(0x1080bee3eec0d92919f40c,24,48),(0x11dd9993f77d77a8c35328,24,51),(0x3fbc60bfde0eeff93655ae0,24,54),(0x6dd9c9eab3156314019c8,25,31),(0x1ac04d1d42d41462effd6c,25,42),(0x3ac7dd395ebc75eaa1bfdc,25,43),(0x5a36fa4c04b74ce91656ee8,25,46),(0x211bab748b3f3d9227d9d3c,25,48),(0x634ecf704f0d5c797cfa6a4,25,50),(0x5556c57659bf51b1329d54,25,53),(0x23e236e90de2a8b11567cc,25,54),(0x39060cb0053daab9f3c5774,26,48),(0x4c89dee841917de5e66a6d4,26,51),(0x194a04b8fab5fe5be7af790,26,54),(0x43d401587651a6d1b58ffe0,27,45),(0x6db9cfd18fe5d98c9e7f6,28,43),(0x2da47fc164c584b10b95f0,28,50),(0x8767bee47867ec99c0d8e,30,43),(0x4626a80128482d0a9d67858,30,50),(0x2f551ab1e776437dee0178,31,47),(0xe1d8daf89dc5768b2da4e4,31,51),(0x57cbbc8725aa8b74c821df4,31,52),(0x39efbf10e59fe7bc2e1094,31,55),(0x7e03706695124fedc0c1658,32,44),(0x16152b8750d2f99e6add000,32,51),(0x3d6f8ee6bd2e50a035e6300,33,44),(0x6b1a75c0de706daf3545aa8,33,45),(0xa3382a2e2c20e57b5365100,33,51),(0x32d0e025289eba796acd49c,33,55),(0x1c45a6fd14304526e3f9a8,35,40),(0x2fc545128391c835079a9f,38,48),(0x300d4f4b217eb1e9e10c18,38,50),(0x5af43a3a3fee1a0d0c3564,38,51),(0x13c7856761d56887658030,38,53),(0xabc0a6552aa0511b18c26c,38,55),(0x2f362f2e5348fd89687ee2a,39,50),(0x3b92aced76c4c4a766122,40,43),(0x51755396be82f8e836ba86,40,50),(0x48ab5771a6b5ca44182cf2,40,53),(0x57562eb4d2bd78f7cdc1e8,41,50),(0x163b1f10001679ea2013c52,42,51),(0x214339430cf5d8efcef2d8,42,52),(0xc3dd1e4a8634ee6cb7878,43,43),(0x1e97983b67fad8da4d4aefb,43,44),(0x2c55a00f06e09f8e6bfe6f8,43,45),(0x46bd8756078138defbdce1,43,46),(0x12a7256c366524aa578cc5,43,47),(0xa720f655cc1d939ac10e1d,43,51),(0x2111c0b368600ddd7c158e3,43,52),(0xe3e3f610a917efab90702e0,44,48),(0x13fee9077fed5ab1f089d290,46,55),(0x5f7ab017d40fde4fea76f18,50,50),(0x126133f297011980776ee04,54,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t2722 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2722

namespace W113Vega13.C08.N2726
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2726
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2726.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x573f6119b9cc481187ceea,0x110020001111,[.raw 2 0x35fff55 31 0x1380202de3501fa3301af2e01af2c112a0326461d1e1901f018641706d215]⟩,⟨2,0x1eb5bf8b70d86d7a7e9c76,0x111021000011,[.raw 2 0x357dff5 41 0x12f0202f73607b635039030352b082a02de2401962002b61f078e18501701961103c2100a0f17ea1b]⟩,⟨2,0x1eeacc01672f4670b06156,0x101101211000,[.raw 2 0x375dd7f 11 0x12c02192d012b012a1907]⟩,⟨2,0xa008dc2252cae015ead34,0x102101111000,[.raw 2 0x37dd57f 6 0x12c02013702]⟩,⟨2,0x552e45406d9ac38094cece,0x1010010002111,[.raw 2 0x1df7fd5 6 0x13602012c02]⟩,⟨2,0x9533577e2c189ab86a2558,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13702012c02]⟩,⟨2,0x5ffbca81441d2e9f307b6e,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0x94f0f1489e384318c24150,0x1000120111100,[.raw 2 0x1fdf55f 41 0x2f73607b635039030352b082a02de2401962002b61f078e18501701961103c2100a0f17ea1b012f02]⟩,⟨2,0x310f18e51e4d446daa9460,0x1001010121101,[.raw 2 0x1f7775d 31 0x1e1383231162b022603c223281a01b4186e176e166e116e0e06b917013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2726.length) := [(0x26a034fb30e406c662baa,3,42),(0xc699bed119fdc7b08262b8,12,31),(0xad39d0fa64fa7b473d282,12,43),(0x2712ee3343b2340b843d94,15,54),(0x15e17db89de2446dafb7c96,16,56),(0x1d1772aabbb9a296f23e38,17,17),(0x503c639dcd49a199c32f64,17,24),(0x65f9105ea0687281035a8c,17,31),(0xfb3b09a5fcdb73d5032d4,18,19),(0x75e44118f3d374e1e4b7f0,18,25),(0x1a69b167417a1d02eae620,18,31),(0x2de886dab85d961b34460,18,43),(0x66bf77a372b079f1098876,18,44),(0xe00821eece576b5339802c,18,52),(0x4fa507a94cb278eb5ac9a0,20,25),(0xa52dd2bb4b60821f98d10,20,35),(0x59b29fecfa7dec923f724,20,39),(0x11e37991805f25bfa78bd4,20,43),(0x1a1764f4dfc9decb3d5116e,20,50),(0x47c68e1ef6d80bffca0b4e,20,53),(0xe9a5acce0b983c9bbdecce,21,51),(0xe26eb7a25b0b86de71fb2,21,52),(0x1239e60a83fc15116662dd8,21,55),(0x18fb117a6f07556e496798,22,35),(0x79366e067432f009246c46,22,47),(0xad08b2d39c0c9cbf6cee90,22,51),(0x5a271ea4496fa94f737a30,22,53),(0x1436c5c162ab486ca3a74d0,22,55),(0xb66704ad26668ed29e6b88,23,53),(0x4517c98406d9c0b58729a8,24,46),(0x1327cd798016a9c021884ca,24,48),(0x9a192df3c6f9e5cf50088e,24,50),(0x4d6e72e2f82e373f5fcc0c,24,54),(0xa4361e787bb969d0177bb4,25,34),(0x123a8b6d623e92237fce6,25,40),(0x53b7d8fa6334f1c38f1944,26,46),(0x5f428df1784ebb177f4fc6,26,53),(0xa06fc1008b9c7a92e35038,26,54),(0x48d3bf9b666f009baf33fc,26,55),(0xb67a36df2cc3f9b3febe80,27,46),(0x7f091b8a681fc6d321d7c,27,50),(0xfe36991ffc594adb35db8e,27,53),(0x3a12f370740c1b04c36fc2,28,47),(0x661c7d6cffdcfb182edf94,28,53),(0xc6a670753b500d57163742,29,50),(0x43da6433bc52ebcbccff66,30,51),(0x273954eec14332cb52818,30,52),(0xb1ace4f3809a370f071e42,30,55),(0x10b60a56c2eee04c359458,31,34),(0x1a0016883c5ae00dbb9c2,31,40),(0x5267f079f09439d72ef9ea,31,51),(0x133ec4a58fe4d9edcdff3a,31,52),(0x15b7e57a77c406c8157cf4,32,52),(0x45be6747f8aa0752660a26,33,51),(0xdb81ffb34360c2f5b7ae18,33,52),(0x120ba7b3bf206f9100a498,34,43),(0x2423195bf439ea9dfaf8a3,38,48),(0x75f2fc199c546ea75286b,38,50),(0xbd4f6e6a3a2409ed0c365,38,53),(0xadae957cd811ebc007c97,38,54),(0x19802456bd448ade81b512f,39,50),(0x5586298e28031735513f73,39,51),(0x1740cb66753cdb0960589,40,43),(0x295f2b73a384c9df25ece0,40,44),(0x4cef778e539d88a088f5c,40,53),(0x11d7342f51414607b45d58,40,56),(0x22f7025d89e1679e1c1efd,41,48),(0xd8e7bf73fe023c693edc4,42,52),(0x62bbd402dbe5dc10b578b,42,53),(0x35afab416bcb8dd1538e1,42,54),(0x8fbc1e5ed1e3ec127ee00,42,56),(0x1210b38b53e7efaf55120,43,43),(0x61f238bcf0bea336ebcbc,43,46),(0x770cbdd1cd0ee7f14e688,43,50),(0x1ea277af36a4818f1ba2fa,43,51),(0x167263238f9a6e5f0defc4,43,52),(0xf35b36721721b9e3d39f0,43,53),(0x1d85b9c9d8de7e97adca61,43,54),(0x6a37857a04c3a26d7d76ab,44,46),(0x3a580eac746d2858877cab,47,50),(0x287f104472b2be937c8a27e,48,48),(0x1754172932e3b68ff118638,48,51),(0x8e657c6ef1fc7e2af3f121,50,50)]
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
theorem conclusion : AffineWireTree.Solves t2726 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2726

namespace W113Vega13.C08.N2727
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2727
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2727.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x1d14389cbf72be3522f48,0x1000120111100,[.raw 2 0x1fdf55f 41 0x2f73607b635039030352b082a02de2401962002b61f078e18501701961103c2100a0f17ea1b012f02]⟩,⟨2,0x11b1bde51868dd21282e,0x2110010001111,[.raw 2 0x35f7f55 8 0x136020b04013802]⟩,⟨2,0x8d14b1bf3e85d4a2f660,0x2001101110000,[.raw 2 0x3f5d5ff 8 0x138020136020b04]⟩,⟨2,0xab23cfd64e1a1402f9a8,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13702012c02]⟩,⟨2,0x95a17bf8086d913f9eba,0x1010010002111,[.raw 2 0x1df7fd5 6 0x13602012c02]⟩,⟨2,0x124381f5f8beb06013840,0x111021000011,[.raw 2 0x357dff5 41 0x12f0202f73607b635039030352b082a02de2401962002b61f078e18501701961103c2100a0f17ea1b]⟩,⟨2,0x14b620e54ae19adfc5a9a,0x101101112000,[.raw 2 0x375d5ff 6 0x12c02013602]⟩,⟨2,0x10470226f67280cc86700,0x110210001111,[.raw 2 0x35f7f55 12 0x1360134012c020208013802]⟩,⟨2,0x419ea83cdc9b81e227fa,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0x8a6b3ddc8906eab1349e,0x1001010120101,[.raw 2 0x1f777dd 25 0xd2b072a012602ac230a1a78183c0e02c50f01360133012c06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2727.length) := [(0x188bf6bba8ca6980822f4,3,3),(0x8492caa1cf395a65518,3,40),(0xa205b7a77883a63f4b8,3,43),(0x744a553eb0a6cecfd5d2,14,52),(0x1ae3bc02c9f22a9ec0354,15,35),(0x242981af79050c0c891f6,15,48),(0x3c5a306d9346cc92ee4ae,15,54),(0x6dfaac1bc12861484a2a4,16,35),(0x1a9a91177b706f143a134,16,48),(0x3ed749390194fde8abbe8,16,52),(0x676177347d2801a847aea,16,54),(0x1304fb8249621f2077a58,17,48),(0x1c060c239488fa59b42a4,17,53),(0x1bf8ad2c5e1d9237668e,18,43),(0xc50bc09fa96857430874,18,44),(0x2966473ae5c471f446790,18,51),(0x110d11f641b29fabbf62,19,48),(0x3ce36ffb1ea86f726b6b4,20,35),(0x379ecd74659cf8d30cda,20,43),(0x2de40a73636296d031fc6,20,48),(0x265727a7b1c6515417df8,20,50),(0x6012105be5f2a21af42e,20,53),(0x5b03f9eb8bd47846e124,21,50),(0x408fc557e03002339da52,22,47),(0x173c1993c151afaf6fae6,22,53),(0xcbbd4eb0782faea06fb6,23,50),(0x2d7c9d3d1a094aaa1314,24,25),(0x313672692a85fbc6cea8,24,31),(0x120f4d08a8d55b9b2312c,24,35),(0x12afcd38237cd22c3691e,24,44),(0x49c0b0dd17951cac14470,24,48),(0x4828aa43255f9e3abe292,24,50),(0x10fb29f20feb53804d28c,24,53),(0x27be982fa5b5da07cddee,24,56),(0x6f188926dd6e424abeb8,25,26),(0x2b8289460133570178aa,25,55),(0x25c85bf93688d85ee05a4,26,54),(0x11a157e85874aef4fa8a8,27,50),(0x6694ceab461d06963db6,28,50),(0x3201b730ae11f6b4ee33c,29,35),(0x1796030eafe91f92fa2da,29,39),(0x4b24b6eb6a0657f1bc284,29,48),(0x288af542d4099db5621f8,29,53),(0x117ee87d0a6dd152567b6,30,52),(0x274acedec9a3db0d4ebf4,31,51),(0x1f2bc4d184f42dd5ee4be,31,52),(0xf1d46e307664892647aa,31,55),(0x44a5622066360324049e,32,48),(0x84d1b58012f41674a4c4,32,50),(0x2a3d26edabebbca27bb16,32,51),(0x14ccf9a94ac3c191db836,32,52),(0x2b0b3397e047f2c6a004,33,35),(0x2af00351b0b541f49090,34,48),(0x191b2b6e7ee474aed364a,34,53),(0x39608d91104a7eebc8866,35,51),(0x2a6d47789f21ffe5bc1f8,35,55),(0x1d725f898878023df8d5f,39,39),(0x1dd67b38397b1ef907b5b,39,55),(0x4d5e87fa457dca0f9b5,40,43),(0x611cef07589031aa6ab6,40,44),(0x1dc0bb7ea8fe39efe83d,42,48),(0x5ecc0b37861350f300,42,50),(0x4e123cd19769927a290,42,52),(0x544c4d2d828cb812652,43,43),(0x8a4480b0159d197333ba,43,45),(0x407e25e4bcfbef58964,43,46),(0x4b9127d275bbc080b8e4,43,48),(0x59dded6d5c356845fc9,43,51),(0xc8ae94fdc12ca1e793f9,43,52),(0x23e6fb96f1ea1cded038,43,53),(0x43bc9e2f528a3e4acdb8,43,54),(0x2eb48e8b7a674475f111a,44,44),(0x502bca4a8f953b8cf3421,44,54),(0x3fc9426566d2177e1b5ba,46,47),(0x1368c0725541b62bf2379,47,55),(0x14819a1ee097c58d0bcb0,49,53),(0x1249f6834fd7673b3bbce,50,50),(0x3c3947c3450a0989c36c4,50,56),(0x48204cfae116394e553,51,51),(0x5ceacac765612522d0bb4,51,56),(0xf53b35e4c1f35c005bdd,53,54),(0x12feffcf53335a062c8f4,53,55)]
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
theorem conclusion : AffineWireTree.Solves t2727 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2727

namespace W113Vega13.C08.N2728
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2728
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2728.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x12463e14ea9cd4c3f34920,0x100101112000,[.raw 2 0x37dd5ff 8 0x137020136020904]⟩,⟨2,0xf627f83057fb1542e5b86,0x100102111000,[.raw 2 0x37df57f 8 0x13702012e020204]⟩,⟨2,0x1544c86e616e21567fd19a,0x100102111100,[.raw 2 0x37df55f 8 0x137020204012e02]⟩,⟨2,0x4d262cbb8bcb62372ca78,0x1010010001112,[.raw 2 0x1df7f57 11 0x13602192c012b012a1907]⟩,⟨2,0x2129ce661bb35358d521e6,0x1010010002111,[.raw 2 0x1df7fd5 6 0x13602012c02]⟩,⟨2,0x2662258533a82600cf1518,0x1000120111100,[.raw 2 0x1fdf55f 41 0x2f73607b635039030352b082a02de2401962002b61f078e18501701961103c2100a0f17ea1b012f02]⟩,⟨2,0x24e541acbd3d97f785dea,0x1011012000111,[.raw 2 0x1d77fd5 8 0x12e020204013702]⟩,⟨2,0x153ad4a397268e7fc1bb30,0x1011010200111,[.raw 2 0x1d77fd5 27 0x1933082b022a012602de220a1a141646154614460e039015013702]⟩,⟨2,0x2cc2d6aa90e947ed7dc614,0x111021000011,[.raw 2 0x357dff5 41 0x12f0202f73607b635039030352b082a02de2401962002b61f078e18501701961103c2100a0f17ea1b]⟩,⟨2,0x1391317109979f583f2b06,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0x38fc3d3faf3a9c259ccfe,0x1010020001111,[.raw 2 0x1dfff55 38 0x13602079d357d3401fa3302f72f089a2c0a2b042a012906a02202fc1b02b61806a00b0baa19]⟩,⟨2,0x284b867f86f759fa73432,0x110101020010,[.raw 2 0x35ddff7 31 0x1330201af3719351931192f0b2b01280a1f141a5a1864161e11500e02ac19]⟩,⟨2,0x800dc21f9a660592f6a06,0x1001010121101,[.raw 2 0x1f7775d 31 0x1af3719351931192f0b2b01280a1f141a5a1864161e11500e02ac19013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2728.length) := [(0x1ea918653797f40873904,12,25),(0x9ddb897b13ee175b54d40c,12,26),(0x4b00e74fe148453a38eec,12,31),(0x7b8552b47a3dae9b570ee,13,46),(0x39611665db9a3bde13c4ae,13,54),(0x16f94a4a3452817e05c0,13,55),(0x420fa4c24778a8b3f1890,14,31),(0x29650356b00f2bfabab814,14,46),(0x4666bccced1633d21a34bc,14,52),(0x503c77c95bba65c26c4650,15,48),(0x255a94a669f8d98f41b5a,16,43),(0x771887a35b5529da8550e2,16,54),(0x684768c7da5b927983e4c,17,18),(0x241b81832a46c574d0895c,17,31),(0x865afaf051c6c99e8fb4,18,19),(0x1fc25c14d4af2fed53417c,18,24),(0x940e5ebb75b48c2c5dd32,18,52),(0x4438f43e53837454c06e4,19,46),(0x2d597a8a6636cae2710720,19,48),(0x2f1a52d60e1133e5293c2c,20,24),(0xa0b274f86f45a50305f096,20,39),(0x9c9b5683925d88b086ea8,20,43),(0xf800db3337adae95a3f76,20,48),(0xa28f18442379a7f6e56ae,20,50),(0x4372df7d28fb1641c0cc2a,20,53),(0x2ce4d4d7b591153eba0ec,21,29),(0xbb74b08efd3a95f7b010a,22,51),(0x8c647892bcb6402bdbc74,22,52),(0xa70802ecf1478dbd587dc,23,29),(0x1bd41169a5e4ddc13dccc,23,43),(0x11fef361d8cd11b8e1f73c,24,24),(0x1bb51ea209be6f5d6eceb0,24,48),(0x278da0c3cf4791e72cc0e6,24,53),(0x1129ce7398d183fc880fc4,25,29),(0x18399ec311bb5b3ce69f70,25,34),(0xc1ccf6188ddad9e734fb8,25,46),(0x1f2791b54e4ea4a1dc9e1e,26,46),(0x1da8de3e9d527f68c78fe8,26,54),(0x12004f93c3e9b6e4e7462,27,42),(0x53d44ddf159adc8314c16a,27,54),(0x1402d4f078997dcdda30f2,28,48),(0x13c05f9a1031b80f21626e,28,51),(0xd07ad58e48df7339305dc,29,31),(0x228aef2d2322800bd1f34,29,42),(0x1d1f015f075953a7634122,29,48),(0x2f3eec08bf1410f14bad74,29,53),(0x12fdb4942e69d2f6a076a6,30,51),(0x16daf848e8bc2a83a8e122,30,54),(0x486e31d6e46a9096ee5b44,31,34),(0x54d098c4abcd53fbb2a7a,32,39),(0x261bdd3dbc3c3561a9f7c2,32,50),(0x7f099bc1e4f7a34231a12,32,51),(0x38a09cc1e176c671c09820,33,51),(0x348f3f67599b7dd6f95bce,33,52),(0xf0431fccd9992ca4d89c62,34,39),(0x258f7a2572ec5bc790f2,38,53),(0x10df7c60442eca43724bbd,38,55),(0x3d66db27cbda25a2b4c93,39,43),(0x374e060ea4b21a5174afe3,39,50),(0x887b3b13026a799f6687,40,43),(0xad6339058dfb27417d339,40,47),(0x4a0e4f55cab46f1b4baad,40,52),(0x6085d5fd20d40d60f39c3,40,55),(0x18ee4d243eae9cc449595,41,48),(0x10e9ef8965f19764aecba,42,46),(0xe7a02db8a9c88ab9cb55,42,47),(0xd3ee70f06e5129b08d73,42,51),(0xd6ce2bd6a078c5461852,42,52),(0x4d238c073b3ea896cfb6d,42,53),(0xd96a8502f376f7fb38f9,43,43),(0x76d3e65a924e12cbc9073,43,45),(0x1d66b632b0b22aedfbe2c,43,48),(0x11bd9b555dd52837ca7cc,43,50),(0x36040413add6f67732b47,43,52),(0x4558d0161a3e37c56d0cc,43,53),(0x5da25e08369c80e57e221,43,54),(0x7fa952a70cc751b8683c5,43,55),(0x2fcfd605761289c05147a0,44,54),(0x29f8e45c3cb2383e6cacf0,50,50)]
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
theorem conclusion : AffineWireTree.Solves t2728 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2728

namespace W113Vega13.C08.N2730
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2730
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2730.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,57392,0x101102111000,[.raw 2 0x375f57f 8 0x12c020137020c04]⟩,⟨2,50366,0x1101102111000,[.raw 2 0x175f57f 8 0x12c020c04013702]⟩,⟨2,1984,0x10012001111,[.raw 2 0x3df7f55 10 0x1370203040136020c04]⟩,⟨2,0x1aee6,0x10012000111,[.raw 2 0x3df7fd5 8 0x13702012c020c04]⟩,⟨2,24261,0x1010012000111,[.raw 2 0x1df7fd5 8 0x137020c04012c02]⟩,⟨2,12242,0x1101102110000,[.raw 2 0x175f5ff 10 0x136020c040137020304]⟩,⟨2,0x3a320,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0x2efe5,0x1010010200111,[.raw 2 0x1df7fd5 11 0x192d012b012a1907012c02]⟩,⟨2,32442,0x1010010201111,[.raw 2 0x1df7f55 23 0x2932d082b032a281f28160a1528120a1002ac11013602]⟩,⟨2,0x24f8a,0x111021000011,[.raw 2 0x357dff5 40 0x12f0206a03502c53203db304b2d302b032a02de1f059e181e1701a01102a2103c0f058a0c13f61b]⟩,⟨2,0x1f6ce,0x1000120111100,[.raw 2 0x1fdf55f 40 0x6a03502c53203db304b2d302b032a02de1f059e181e1701a01102a2103c0f058a0c13f61b012f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2730.length) := [(6575,0,0),(13468,0,1),(13313,0,2),(13067,0,3),(13819,0,4),(13147,0,5),(12918,0,6),(13708,0,7),(13009,0,8),(13641,0,9),(13662,0,10),(13405,0,11),(13561,0,12),(6679,1,1),(13369,1,2),(13404,1,3),(13265,1,4),(13325,1,5),(13366,1,6),(13346,1,7),(13389,1,8),(13341,1,9),(13290,1,10),(13289,1,11),(13337,1,12),(6525,2,2),(13460,2,3),(12692,2,4),(13845,2,5),(13719,2,6),(13241,2,7),(13875,2,8),(13462,2,9),(13365,2,10),(12844,2,11),(13108,2,12),(6758,3,3),(13089,3,4),(13385,3,5),(13406,3,6),(13377,3,7),(13442,3,8),(13373,3,9),(13413,3,10),(0x5d25b,3,11),(0x1d423,3,12),(0x8b9a2,3,14),(0x3a452,3,17),(0x7e6b9,3,18),(0x9b42d,3,32),(0x19d95,3,33),(6615,4,4),(14014,4,5),(13777,4,6),(13123,4,7),(13732,4,8),(13338,4,9),(13209,4,10),(12992,4,11),(13360,4,12),(6350,5,5),(12871,5,6),(13448,5,7),(12823,5,8),(13226,5,9),(13425,5,10),(13840,5,11),(13421,5,12),(6483,6,6),(13428,6,7),(13005,6,8),(13411,6,9),(13640,6,10),(13567,6,11),(13123,6,12),(6677,7,7),(13472,7,8),(13311,7,9),(13140,7,10),(13139,7,11),(13453,7,12),(6462,8,8),(13216,8,9),(13475,8,10),(13854,8,11),(13407,8,12),(6580,9,9),(13067,9,10),(13528,9,11),(13592,9,12),(0x542850,9,55),(6567,10,10),(13463,10,11),(13299,10,12),(6267,11,11),(12766,11,12),(6641,12,12),(57939,12,43),(0x1b3d16,12,47),(0x17bcb0,12,48),(0x161712,12,52),(9217,13,43),(74032,14,14),(84381,14,45),(45549,14,46),(0x556e5,14,48),(0x39ef7,14,51),(0xc7bcc,14,55),(8271,15,43),(0x2cb5e,16,51),(0x32be5,16,52),(0x54021,17,51),(0x692bc,17,53),(0x305f4,18,44),(0x257b3,18,46),(75162,18,51),(44153,18,52),(15718,19,46),(0xbfaa4,20,45),(0x5a85c,20,48),(94386,20,55),(2465,21,52),(34259,22,43),(0x58c1b,22,51),(2547,23,43),(0x3f379,24,45),(0xa6762,24,48),(0x73ded,24,50),(27628,24,53),(0x1e5fa,24,55),(0x5a00d,26,46),(0x250cb,29,35),(0x655be,29,53),(19610,31,43),(0x3d861,31,51),(0x512bc,31,52),(0x3f78e,32,48),(0x4df76,32,52),(17669,33,43),(0x19cbf,33,52),(0x1b16f,34,48),(0xe4dd3,35,46),(0x2ef4b,35,52),(0x1245c0,36,47),(0x1e4db6,36,51),(1946,41,43),(43285,43,45),(52664,43,48),(47454,43,52),(44116,43,53),(8142,43,55),(0xdb579,45,45),(66092,45,48),(0xd6269,45,52),(0x62f18,45,55),(37498,46,46),(62949,46,47),(0x27a61,48,48),(0xab01e,48,51),(0x6c70c,50,53),(0x1148e7,50,55),(0x1370fe,51,55),(0x215a6,52,52),(0x5e08a,52,53),(0x6e68c,52,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(860,![27,-1,10,0,-16,2,29,-12,0,-30,-29,40,30]),(109,![25,-5,-36,0,-30,40,27,-15,35,3,-11,-40,-14]),(0x1e420,![2,1,-1,0,-1,0,-2,3,-1,2,-2,-2,4]),(272,![19,8,-9,0,-12,-4,-21,28,-8,22,-16,-16,40])]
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
theorem conclusion : AffineWireTree.Solves t2730 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2730

namespace W113Vega13.C08.N2735
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2735
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2735.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x3201e71feeddecca100,0x101101210000,[.raw 2 0x375ddff 23 0x1360202932d082b032a281f28160a1528120a1002ac11]⟩,⟨2,0x48bda4342a79d333300,0x101101211000,[.raw 2 0x375dd7f 11 0x12c02192d012b012a1907]⟩,⟨2,0x601b3fa75d57f666100,0x1101201011001,[.raw 2 0x177dd7d 10 0x13a0201380134012d06]⟩,⟨2,0xc5929a7ff455829dd00,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0x456f20250a004706300,0x211010000111,[.raw 2 0x3d77fd5 10 0x13902013b0137013506]⟩,⟨2,0x32a666ce3e3e6cfc900,0x111021000011,[.raw 2 0x357dff5 36 0x12f024b3a02c5357d3201c8304b2d122b032a01821f028418321164101e0f640c07cf1b]⟩,⟨2,0x97be88cda8ab671cc00,0x210011000111,[.raw 2 0x3df5fd5 10 0x13b0139013506013702]⟩,⟨2,0x73936d9f44acbdab900,0x1010010200111,[.raw 2 0x1df7fd5 11 0x192d012b012a1907012c02]⟩,⟨2,0x42ad1021f93e6871c00,0x1010010201111,[.raw 2 0x1df7f55 23 0x2932d082b032a281f28160a1528120a1002ac11013602]⟩,⟨2,0x1affc791dbcc9117400,0x1001010121101,[.raw 2 0x1f7775d 31 0x5390a350531052f012b021f021a0618081602120611020e0a031e1b013302]⟩,⟨2,0x133be508a3e23003da00,0x1000120111100,[.raw 2 0x1fdf55f 36 0x4b3a02c5357d3201c8304b2d122b032a01821f028418321164101e0f640c07cf1b012f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2735.length) := [(0x377f40c6563b672aa880,1,46),(0x1424bc0f6d4baaeb19200,3,12),(0x20212922677b4be5000,3,14),(0x49ed4c22c7b4d4d7400,3,32),(0x572402e4eafa89cdb00,3,38),(0x347335c52aea95cfd00,3,42),(0x468151a5aa0edd1acae,3,43),(0x553275cc6f371adf0b80,3,50),(0x59e99ad25e79f5967c00,11,59),(0x283e5ed762a5524d700,12,57),(0x1181ae5a8a1adcd19b6,13,43),(0xde44bfe4099d983780,14,52),(0x3ecae771a7c4eb16700,14,55),(0xd04834480d37888b6c0,15,48),(0xa5a1b70b0a4657d90c,16,43),(0x64d4770852fe5180100,16,51),(0xcd8607d0a4ed116f980,16,52),(0x11e65415a9616457ff00,17,51),(0x34bf71624423ec4acf60,17,53),(0x56e95729fe5a670220,18,43),(0xc73b48b0730fbf6ec60,18,53),(0x2f35da5067b80622500,20,45),(0x16773959f3e7b771f300,20,48),(0x771bcf0f19c557dbd6,22,43),(0xae13c6f8271c978d200,22,46),(0x9aed3fd5be16858a000,22,51),(0x1302e49a86cec7e1c60,23,48),(0x20447f5a670c64078800,24,45),(0x22cf47ff1b70773302c0,24,48),(0x197a541cd38278dac500,24,50),(0x4adeb01f2347e287a0,24,53),(0x5fc1aef0ab7d768d580,27,53),(0x20ff606a6598e7cfb680,29,53),(0x5e9f114b06b75c672e0,31,48),(0x12ad9787e929fad45e80,31,52),(0xc1bfa849da707bbaba0,31,53),(0x60460b69e8671cd2c80,32,51),(0x106f1340a0c6609ccd00,32,52),(0x101afed8ef2f5c3f26e0,32,53),(0x4ada70f7277f4b6540,33,43),(0x58aad3a8b4ae84d9a0,33,48),(0x90a365de87db579be00,35,46),(0x2c3938840f100a0e880,35,51),(0x195f399a4881125e2e00,35,55),(0x157209105504ec9d800,35,58),(0xcdc805f23deef70fd0,38,48),(0x191c7f8be7ed458eed00,39,50),(0x55bc2a8e2bcc6056df,40,43),(0xd94266a9fa179ee5a0,41,48),(0x4e7b835bcafdf35eb0,42,48),(0x2ee255f252a58ea97fb,43,45),(0x41158ea8eedf7ef2910,43,46),(0x864587f024653994b37,43,48),(0x3cd815e8fd0f58ee629,43,52),(0x1cc6ac3b0aad827c29,43,55),(0x9e9c1dee1d65d3229,43,58),(0x875a7a37403c7b1bf40,44,59),(0x83c3a86d54eee1631a00,45,45),(0x6390da13e15a9f2b33c0,45,46),(0x9d536814242fd196180,45,51),(0x375d942c82f89a1159c0,45,52),(0x12eb270da0398b0a0360,46,46),(0x3e0682d6b8d8c98b5300,46,47),(0x17e15b9b232df6486ac0,46,56),(0x173d38a3d7a32724b0d0,48,48),(0x504498c41d8914b68f30,48,51),(0x1d66981c1279dc51a360,50,50),(0x56a9231e0b37c6171700,50,51),(0x69b2960d727fe0f5720,50,53),(0x1eb91217c06103ff5e80,50,56),(0x26553c854d7221a9c400,50,57),(0x39232c824552c34db280,51,59),(0x86ee9ecce4d5d14bff10,52,53),(0x2fd7ee5b6e6ba017e140,52,57),(0x31a28f65ef95ae637e80,52,59),(0x2296b0c92af375c0f4b0,53,54),(0x291f10d26296068b8010,53,55),(0x219ba3423cd3ddf6dfc0,54,59),(0x354c4d627bd3abb3c000,55,55),(0x92a631854fcdf6d39600,55,59),(0x46f0770f283167fa5ea0,59,59)]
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
theorem conclusion : AffineWireTree.Solves t2735 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2735

namespace W113Vega13.C08.N2736
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2736
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2736.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x290c7,0x101101210000,[.raw 2 0x375ddff 23 0x1360202932d082b032a281f28160a1528120a1002ac11]⟩,⟨2,38616,0x101101211000,[.raw 2 0x375dd7f 11 0x12c02192d012b012a1907]⟩,⟨2,0x22f10,0x1101201011001,[.raw 2 0x177dd7d 10 0x13a0201380134012d06]⟩,⟨2,0x1cd4c,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0x27003,0x1001020111000,[.raw 2 0x1f7f57f 21 0x13b0203041935012b012a0a210a1f141b0a104b0f]⟩,⟨2,48754,0x1001010121000,[.raw 2 0x1f7777f 32 0x13b0203040539783801eb330a300a2b0e2a01bc21021e2a1a2e0f320e04d817]⟩,⟨2,4425,0x1010010200111,[.raw 2 0x1df7fd5 11 0x192d012b012a1907012c02]⟩,⟨2,0x2abbc,0x1010010201111,[.raw 2 0x1df7f55 23 0x2932d082b032a281f28160a1528120a1002ac11013602]⟩,⟨2,0x1a05c,0x1001010121100,[.raw 2 0x1f7775f 35 0x13b0203020206643402de33642e322d0c2b062a01295a21141e141c1413281204f119]⟩,⟨2,37489,0x111021000011,[.raw 2 0x357dff5 36 0x12f024b3a02c5357d3201c8304b2d122b032a01821f028418321164101e0f640c07cf1b]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2736.length) := [(892,0,0),(2981,0,1),(2869,0,2),(2820,0,3),(2306,0,4),(2613,0,5),(3248,0,6),(2242,0,7),(2762,0,8),(2847,0,9),(2828,0,10),(2928,0,11),(2620,0,12),(1591,1,1),(2362,1,2),(2518,1,3),(2842,1,4),(2087,1,5),(2975,1,6),(1997,1,7),(2852,1,8),(2490,1,9),(2479,1,10),(3307,1,11),(2799,1,12),(0x1c4598,1,58),(1152,2,2),(2524,2,3),(2570,2,4),(2661,2,5),(2119,2,6),(2767,2,7),(2766,2,8),(2174,2,9),(2879,2,10),(2173,2,11),(2387,2,12),(1262,3,3),(2817,3,4),(2520,3,5),(2498,3,6),(2557,3,7),(2545,3,8),(2507,3,9),(2533,3,10),(2514,3,11),(0xb4f826,3,12),(0x436eb,3,14),(0x121ee2,3,32),(20835,3,42),(59240,3,43),(0x2890c7,3,45),(0x3180da,3,50),(0xf9edf,3,51),(0xc1d74,3,53),(0x6207ee,3,59),(873,4,4),(2795,4,5),(2422,4,6),(2835,4,7),(2998,4,8),(2461,4,9),(2711,4,10),(2874,4,11),(2952,4,12),(1408,5,5),(2289,5,6),(2898,5,7),(2335,5,8),(2570,5,9),(2644,5,10),(1973,5,11),(2291,5,12),(1027,6,6),(2518,6,7),(2778,6,8),(2671,6,9),(2770,6,10),(2638,6,11),(3042,6,12),(1420,7,7),(2315,7,8),(2607,7,9),(2866,7,10),(1798,7,11),(2032,7,12),(1096,8,8),(3175,8,9),(2293,8,10),(2754,8,11),(2914,8,12),(809,9,9),(2609,9,10),(2929,9,11),(2259,9,12),(821,10,10),(3214,10,11),(2868,10,12),(1290,11,11),(2786,11,12),(1112,12,12),(71789,12,43),(0xdde19,12,48),(0x7e9b7,12,52),(438,13,43),(90619,14,18),(59526,14,22),(0x28c40,14,35),(74216,14,46),(0x547ad,14,56),(0x5a246,14,58),(0x5dc26,14,59),(10245,17,43),(0x48f2f,17,48),(0x2ac83,17,56),(0x34c5e,17,59),(4384,18,43),(14887,18,51),(0x38300,18,53),(37399,22,43),(78546,22,46),(63304,22,59),(62,24,43),(2314,24,53),(8217,26,43),(18814,29,43),(53610,31,32),(72945,31,45),(0x9b7fe,35,46),(71597,35,50),(0x14b6b7,35,51),(0xb2de6,35,56),(0xc41dc,35,58),(89139,35,59),(0x2ff36,36,51),(2009,43,43),(56891,43,45),(49768,43,46),(74589,43,55),(0x1ce2c7,45,46),(0x245306,45,48),(0x11a964,45,50),(0x1a3d9,45,52),(0x1caf67,45,57),(0x1e7748,45,59),(0xec2cc,46,46),(0xaf94c,46,48),(0xe6d22,46,56),(0x88708,46,57),(0x2c912,47,58),(0x43116,48,48),(0xa6a5e,48,50),(0x5c6d2,48,51),(4870,48,59),(17726,50,52),(0x1d36a,50,53),(51143,51,52),(0x129034,52,53),(0xce23f,53,55),(0xd0e9e,53,56),(0xe789b,53,57),(0xfd13c,53,58),(0x104aab,53,59),(0x3af18,56,56),(0x1a8427,56,59),(0xd4352,58,58),(27750,59,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(397,![22,-10,-6,0,-22,10,-11,28,16,-38,-40,38,12]),(385,![5,3,-28,0,-16,-2,-17,-5,33,-33,40,-15,-15]),(454,![14,40,-12,0,3,-27,16,-33,15,6,3,34,20]),(1964,![22,13,-7,0,-17,-3,-40,14,-10,26,5,-16,34])]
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
theorem conclusion : AffineWireTree.Solves t2736 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2736

namespace W113Vega13.C08.N2738
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2738
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2738.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x13760cb3dd59bf3cc58575c2,0x1012010001111,[.raw 2 0x1df7f55 6 0x13b02013602]⟩,⟨2,0x111bfcfc55f8b45bcc9d264,0x10011200111,[.raw 2 0x3df5fd5 29 0x3c3a0a380a350a2e012b142304210220141f021910150e124b19013702]⟩,⟨2,0x121fb392266fd31ec6f8a0a0,0x101101210000,[.raw 2 0x375ddff 23 0x1360202932d082b032a281f28160a1528120a1002ac11]⟩,⟨2,0x80a63eed09f26fa9e064a70,0x102101110000,[.raw 2 0x37dd5ff 6 0x13602013b02]⟩,⟨2,0xaf435060408ca844f174fb4,0x1010010200111,[.raw 2 0x1df7fd5 11 0x192d012b012a1907012c02]⟩,⟨2,0x12a3564c750910bdaebf420,0x1010210001111,[.raw 2 0x1df7f55 8 0x13b022404013602]⟩,⟨2,0x15d7e4f1b5d90a3a0cce6d2,0x1101101210001,[.raw 2 0x175ddfd 24 0x193719350b2b0c2a09290a1d6e12641104a611013a020304]⟩,⟨2,0xae55332654f5f4cbc8b68ce,0x1101101211001,[.raw 2 0x175dd7d 26 0x22a012903281e210a1e1e1a0a147a1214110a0d02ca15013a02]⟩,⟨2,0xc94509710853b0878c7eb72,0x1021011000011,[.raw 2 0x1f75ff5 29 0x12e020f3b0f3a193937370f340f320f30022b2a2004140410060e6919]⟩,⟨2,0x159e119da57cfe3150af128e,0x1000120111100,[.raw 2 0x1fdf55f 40 0x6a03502c53203db304b2d302b032a02de1f059e181e1701a01102a2103c0f058a0c13f61b012f02]⟩,⟨2,0x470346a8abcb505ed755b2c,0x120100111100,[.raw 2 0x37df55f 29 0xf3b0f3a193937370f340f320f30022b2a2004140410060e6919012e02]⟩,⟨2,0xb2dcce1a615688c816a636e,0x111021000011,[.raw 2 0x357dff5 40 0x12f0206a03502c53203db304b2d302b032a02de1f059e181e1701a01102a2103c0f058a0c13f61b]⟩,⟨2,0x8a77c312018874b97d4fada,0x110120000111,[.raw 2 0x35dffd5 12 0x139022404013b0135012c06]⟩,⟨2,0x10ede5bfcfa328a972dbfd2,0x1101121011001,[.raw 2 0x175dd7d 23 0x1e370a350a2f142e012b0e1f06180611020e1913013a02]⟩,⟨2,0x754a5f94085cb7cc55c2a,0x110210001011,[.raw 2 0x35f7f75 10 0x1340203040138020c04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2738.length) := [(0x3424646b624279311f890a80,3,14),(0x821b1378a689e6cd2c84eb0,3,32),(0x151ed5ba21426432d0a5fcce,3,38),(0x2898bcc7a4720e5af4468a2,3,42),(0x1a69aef09223eb0911575c4d2,3,50),(0xc5d113b582ba7961417cf0d8,12,31),(0x211a000fcd2adfc0616ca40,14,31),(0xf358b857ff83c1c8e5aecae,14,53),(0x2fd20c78998a7bed0692639a,15,48),(0xb2e9977d802619b5a444054,15,58),(0x26083093412cd7aee77ad14,16,43),(0xfeae94bebc77a716c35dcb2,16,51),(0xbffe2b071a973630688ad88,16,52),(0x2c72321b5e392b349a8c0546,16,58),(0xab6f87d5614d63c7789c430,17,48),(0x2b81fba03261dc4dd8a89c30,17,52),(0xc0ec519ce935a65ab3fd876,17,53),(0x7c2a29a1df5b42bfd701032,18,51),(0x24ad961e43dd58430c2b9446,18,52),(0xb7966a91bc48f25801f2fb2,19,48),(0x42b2eec049d5138ce205b202,20,48),(0x1eb5f0c050295d78e894d6d6,20,53),(0x2b35aee9fe8400a9076353c6,20,58),(0x2a0868e4515113ca7dc89d1c,22,46),(0x18eff7bdac4c47a793497d0,22,48),(0x76f62ac66a31928d6446fe,23,43),(0x3e6d22c43dd6209366d4888c,24,36),(0xe3f79c62f4b73370a0957e2,24,50),(0x2a47b977846c0c2a98bef34,24,53),(0x25dece6f181fa94cc5440680,25,46),(0x130d0ba30cf022815c6abf0a,26,48),(0xa671e31963c74eea6fbff66,29,53),(0x5d7a243a0af8523b6df3c1c,30,52),(0xcc15501262f65ff10cdea58,31,32),(0x68ae765f3a0ab5b5d60c8,31,43),(0x536fc5f2ee22cdb4ff663e4c,31,51),(0xbd88da6dfa01e77b329e60e,31,52),(0xf4f01c06746f53e2ad14db4,31,55),(0xea8e8e2c241d652404ce4de,32,48),(0x7c2a29a1df5b42bfd701032,32,51),(0xb9bca70b87cfbadf3bc0e8,32,52),(0x530c2ee0bc0b8f5ef1116dc,33,58),(0x4dfafeb8c2a3545bce0bdbde,36,44),(0x31870b25f9d8e74899808222,36,51),(0x1cf659daec4a3df7c3600d70,36,57),(0x19c68e5fad5170a38f34624e,36,58),(0x88bde060c13a4d81107d20,38,53),(0x67fff0b2ea37b54c6a726e3,39,43),(0x5b4a8e3943da476407361a,40,43),(0x2043da33bc5e8b503b215a,41,43),(0x75a7abaa41192dcca7885d,41,48),(0x3d25ad74bbb62189338d7d2,42,52),(0x5b9f9b69621f62be0136d,42,53),(0x14f51e43388af2498c0fd92,42,58),(0x5eb4200895e4a35db6aeff,43,43),(0xc1e7238ee465385ae959598,43,45),(0x327189bd23e9097dbccbbd9,43,46),(0x49aed3a68cadb4bc5ff2c2e,43,48),(0x3de00e989b978a617e4addc,43,51),(0x41bb0445423d59634cfa5f4,43,52),(0x845cc1286840b33d159393,43,53),(0xa0171506d3108ea286feeca5,45,59),(0x106ce13f0efe5b4ef21df,46,46),(0x124e8e04182059a6383a382a,46,56),(0x731a80d00414807ada7ced73,46,58),(0x4708c72476448d1d4f46c207,48,55),(0x6b17736964343d7cc76e8097,49,52),(0x4fe347a5ffbb117d09d56056,50,50),(0x12984df6e38150b773d0c9ea,50,51),(0x80a8839c8144961e3bd50e72,50,58),(0x3320936ffb9dcd06da23098a,50,59),(0x59b1f0b0a848041180cb95c0,51,58),(0xcdc8d673a864217c04a8db96,53,55),(0x3361c6b834b0f70935076f5a,53,56),(0x264716fceb9f54564c1ed0b8,53,57),(0x4025d1b92af318218b69a5c7,56,56),(0x8b1f187a2816454d955a5700,59,59)]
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
theorem conclusion : AffineWireTree.Solves t2738 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2738

namespace W113Vega13.C08.N2739
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2739
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2739.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 28 → CachedRows.Data := ![⟨2,0xb60bcf51846c0bff68b0c6,0x211010001111,[.raw 2 0x3d77f55 10 0x139020304013b020c04]⟩,⟨2,0x57a26e3369e3c0a46bdde0,0x1011012000111,[.raw 2 0x1d77fd5 33 0x193814321430372e052d012b0221021f0218021602111c0e1e03501b013b020304]⟩,⟨2,0x9c7be57ffea19ff803f5b4,0x1011010200111,[.raw 2 0x1d77fd5 21 0x193a022b022a14160a140a110a0d4b0f013b020304]⟩,⟨2,0x27c1366258438913164d24,0x1011010201111,[.raw 2 0x1d77f55 29 0x22a0129022801261e210a1e1e1a0184160a140a110a0d02ca17013b02]⟩,⟨2,0x29f1818aacbcb37d68e6ee,0x1201100111000,[.raw 2 0x1f5f57f 25 0x13702193b193a05390535012b0a2302210e1f160e28034115]⟩,⟨2,0x7bf0f35cb0c2cd2604da48,0x100102110100,[.raw 2 0x37df5df 10 0x13b020204012e020304]⟩,⟨2,0x34168098bf5837eeaa7868,0x100102111100,[.raw 2 0x37df55f 21 0x1e3b193a012b02200c1f021a161132033c11012e02]⟩,⟨2,0x5b8cbcdef657938d2b11bc,0x1001120111000,[.raw 2 0x1f5f57f 57 0x2c53702ac3502c534193302ac2e02ac2c0c2b0228141902981801821405bc03088119193b193a05390535012b0a2302210e1f160e28034115]⟩,⟨2,0xe5254309253a8be2e0f7d4,0x100102111000,[.raw 2 0x37df57f 33 0x13b020304193814321430372e052d012b0221021f0218021602111c0e1e03501b]⟩,⟨2,0x29e50ba234c432d614c21a,0x1101100211000,[.raw 2 0x175fd7f 31 0x13702233b193a0a380a350a2e012b142304210220141f02190e1610154b1b]⟩,⟨2,0x46d4ae0437ba1b380ef48,0x10011200111,[.raw 2 0x3df5fd5 31 0x233b193a0a380a350a2e012b142304210220141f02190e1610154b1b013702]⟩,⟨2,0x10095152ea391d0b63939b0,0x1101101210001,[.raw 2 0x175ddfd 24 0x193719350b2b0c2a09290a1d6e12641104a611013a020304]⟩,⟨2,0x1205fc5b4a7b1173e716f48,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0x135ea0da78f8bf96d0f8f4,0x1011012000011,[.raw 2 0x1d77ff5 21 0x12e021e3b193a012b02200c1f021a161132033c11]⟩,⟨2,0x1ce137a368647df55eb8c,0x100120110100,[.raw 2 0x37df5df 31 0x1823b0f3a50390f35042b0c1f081e2e1806111a100e0e018217012e020304]⟩,⟨2,0x465177a9eb27ee95bac6e2,0x120100111100,[.raw 2 0x37df55f 25 0xf3a053923370f32012b06210c2002140210060e2d15012e02]⟩,⟨2,0x758676f6af5d5101b6eb8,0x1010010200111,[.raw 2 0x1df7fd5 11 0x192d012b012a1907012c02]⟩,⟨2,0x3a0dab06dbf75e59c55470,0x1010010201111,[.raw 2 0x1df7f55 23 0x2932d082b032a281f28160a1528120a1002ac11013602]⟩,⟨2,0x65d8b571affa936e49040,0x1001010121101,[.raw 2 0x1f7775d 31 0x5390a350531052f012b021f021a0618081602120611020e0a031e1b013302]⟩,⟨2,0x114cad052f541f152aa7f0c,0x110021000111,[.raw 2 0x35fdfd5 57 0x193b193a05390535012b0a2302210e1f160e2803411502c53702ac3502c534193302ac2e02ac2c0c2b0228141902981801821405bc03088119]⟩,⟨2,0x13b940ac0febdc89acc6c88,0x1001120110000,[.raw 2 0x1f5f5ff 45 0x193b193a323719351934322e012b012a0a1d28186415193b193a05390535012b0a2302210e1f160e01aa034115]⟩,⟨2,0xc7be5c73140293079dd850,0x1000120111100,[.raw 2 0x1fdf55f 40 0x6a03502c53203db304b2d302b032a02de1f059e181e1701a01102a2103c0f058a0c13f61b012f02]⟩,⟨2,0x16e3315c8123f46b206958,0x1101121010001,[.raw 2 0x175ddfd 29 0x143b19370a350534142e012b0c1f041d0e1804120e0e2317013a020304]⟩,⟨2,0xeaf1075edb91924f0fa78,0x1101121011001,[.raw 2 0x175dd7d 23 0x1e370a350a2f142e012b0e1f06180611020e1913013a02]⟩,⟨2,0xdf8789b924680aed4687ee,0x10011020111,[.raw 2 0x3df5fd5 42 0x8cc3a02de3805ee3503902f06b92e2c2b0e2605c62101aa1f018c1a028e1801be0e3c0d0f851b013702]⟩,⟨2,0xf4f10492b37409b189f70,0x100100111120,[.raw 2 0x37df55f 12 0x13b01390130020308012e02]⟩,⟨2,0x10b63242204a879a331c8e,0x110101020010,[.raw 2 0x35ddff7 31 0x1330205390a350531052f012b021f021a0618081602120611020e0a031e1b]⟩,⟨2,0x24503a6657ef39c8207a8e,0x110101021010,[.raw 2 0x35ddf77 28 0x1330203040196390196350d2b072a01260a1a3c183c163c1102c513]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2739.length) := [(0x10c506bd7199f1e9052c6c,3,38),(0x14ee1188b194c92b34c4548,3,40),(0x128a2f436a398efa738cae6,3,42),(0x333b3a66c20bdd952371354,14,14),(0x3b4c324c15879c446dfcc60,15,48),(0x3e7b6db7156e3d82383ae8,16,43),(0xecde8c0c54051f407d86c,17,48),(0xf53a74ac5a291d26ace758,17,55),(0x2f68645c34b1826de6c0764,17,59),(0x44b791daf336835fcb8778,18,18),(0x12be24d48315d68437ea2a,18,43),(0x182feaaca0f3ee47ae99b8,18,56),(0x1f429dd5650ca961a8ca43c,18,59),(0x103e001563930cddfc13c68,19,48),(0x22ec991a2273de30c15a6bc,20,24),(0x5c6c5c30c6e0d97a601318,20,25),(0x44a462035738b01807c5dc,20,46),(0x2e9a5627c5060873c4945aa,20,48),(0x1985a3ccb681ce74406c0c8,20,51),(0xfc88b77994d0b8a543a6fa,20,53),(0xad138f4797153b59329a046,20,58),(0x58833aaaf6961ba37ad8e,22,43),(0x429885eeeb901d6553a4a6e,22,46),(0x19e6fd103f778347a6eb844,23,29),(0x116c3517ebed522e12baf50,23,55),(0x15f89d08786f5cd93fbf7a,23,56),(0x2051b5c90d835d9e4ea73c,24,24),(0x4081fe66adec3d2d1913fc,24,25),(0x2f8ab4f331cb80de4f275c,24,43),(0x131a0dda4b97ed51ebb980c,24,53),(0xb27cf7f34c5392f312d644,25,29),(0xc80b7b15a39c61f6c33d02,25,46),(0x129614b500ca7f21dc2c37a,25,56),(0xaf50948f46e4fd447f6ca,26,43),(0xe0ec068269f9cb67b46a8a,26,55),(0x175d80d45c3da072ab938c4,27,58),(0x40c6a8f208ec47724ea38,28,43),(0xa2368c089b9145c8060c40,29,53),(0x125cd2017295c8f5fac55ae,30,50),(0x1187bab428bef66fdb63f52,30,52),(0x209d924fae6b6ff482aaba4,31,52),(0x58b58d04e03369fed17fba,31,55),(0x28f2150f9a541e58df21e6,31,58),(0x42baf7d7145865a8d8274,32,43),(0x11cf36fdf8c02566ef065b4,32,51),(0x1e4cc07d8a32a994775a6f2,32,59),(0x454d4ca750b159ecdb36394,33,51),(0x1a3998c158eeaff9a399d94,33,58),(0x22affd0461f5c36dd5d7af,38,48),(0x5b3541c59c2b15eb8720e8,38,50),(0x43a03d496837ec5c349f0b,38,52),(0x18fc875b809ffc5fc48e7e,38,58),(0x2d5c5ad62ab97411a5f24,40,43),(0xaa9503f99f9fc76e78ae6,41,43),(0x5fc80c11e1a42bb0c0b866,41,46),(0xc3abfab68676e11cdca0,42,43),(0x3e2ff36a2dbad05fe444bb,42,51),(0x3bea5389ad35273a74bf6b,42,52),(0x1e41216ba7c613500f7694,42,58),(0xb43bbb268dd1a9ac25a913,42,59),(0x111efca951ce818d0a0fd,43,43),(0x7947818dd7df55cb6d00fd,43,58),(0x1353421ad1f0159bb7c415b,48,48),(0x192f11aff2a2330f9a96f70,56,59)]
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
theorem conclusion : AffineWireTree.Solves t2739 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2739

namespace W113Vega13.C08.N2740
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2740
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2740.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,73771,0x1000102111100,[.raw 2 0x1fdf55f 8 0x139020204012f02]⟩,⟨2,1133,0x111012000111,[.raw 2 0x3577fd5 8 0x12f020204013902]⟩,⟨2,0x1a8e7,0x101101211000,[.raw 2 0x375dd7f 11 0x12c02192d012b012a1907]⟩,⟨2,24274,0x111012000011,[.raw 2 0x3577ff5 8 0x12f020139020204]⟩,⟨2,0x25d49,0x111021000011,[.raw 2 0x357dff5 34 0x12f027d3901c8354b304b2d122b032a14206e1f0284181e1178100a0f140e06a01b]⟩,⟨2,0x3da88,0x1000120111100,[.raw 2 0x1fdf55f 34 0x7d3901c8354b304b2d122b032a14206e1f0284181e1178100a0f140e06a01b012f02]⟩,⟨2,0x28f5c,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0x1a548,0x1010010201111,[.raw 2 0x1df7f55 23 0x2932d082b032a281f28160a1528120a1002ac11013602]⟩,⟨2,77514,0x1001010121101,[.raw 2 0x1f7775d 31 0x5350531052f012b0a23021f021a0818061602120411040e0a031e1b013302]⟩,⟨2,31408,0x1001201111000,[.raw 2 0x1f7d57f 10 0x1390209040134020204]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2740.length) := [(5468,0,0),(11095,0,1),(11048,0,2),(10935,0,3),(10991,0,4),(10974,0,5),(11015,0,6),(11010,0,7),(11016,0,8),(11092,0,9),(11093,0,10),(11043,0,11),(10989,0,12),(5496,1,1),(11019,1,2),(11054,1,3),(11112,1,4),(11057,1,5),(11028,1,6),(11005,1,7),(11037,1,8),(10993,1,9),(10986,1,10),(11016,1,11),(11018,1,12),(5518,2,2),(11069,2,3),(11045,2,4),(11052,2,5),(11025,2,6),(11040,2,7),(11032,2,8),(10992,2,9),(11025,2,10),(11029,2,11),(11019,2,12),(0x4fc242,2,57),(0x1e026b,3,3),(10897,3,4),(11087,3,5),(11034,3,6),(11075,3,7),(11069,3,8),(11013,3,9),(11052,3,10),(11074,3,11),(0x971d6e,3,12),(0x868ff,3,14),(46232,3,43),(0xd7ace,3,45),(0x20f274,3,50),(0x21990b,3,51),(0x71a35,3,52),(0x29c146,3,55),(5485,4,4),(10920,4,5),(11040,4,6),(11027,4,7),(10968,4,8),(11120,4,9),(11107,4,10),(11056,4,11),(10983,4,12),(5534,5,5),(11022,5,6),(11077,5,7),(11056,5,8),(11047,5,9),(11054,5,10),(11036,5,11),(11076,5,12),(5535,6,6),(11021,6,7),(11042,6,8),(11033,6,9),(11022,6,10),(11054,6,11),(11026,6,12),(5520,7,7),(11067,7,8),(11008,7,9),(11013,7,10),(11019,7,11),(11043,7,12),(5521,8,8),(11020,8,9),(11039,8,10),(11038,8,11),(11057,8,12),(5503,9,9),(10974,9,10),(10985,9,11),(11051,9,12),(5497,10,10),(11022,10,11),(11021,10,12),(5529,11,11),(11012,11,12),(0x141e6b,11,52),(0x14414e,11,57),(5538,12,12),(0xf0d9c,12,48),(13764,13,43),(0x46ead,14,35),(0xd5fea,14,48),(46294,14,56),(15739,15,43),(6575,16,43),(0x268cd,17,31),(21013,17,35),(0x4a50e,17,54),(14407,20,43),(0x9187e,20,45),(0x4f4fa,20,48),(87253,20,50),(36774,22,24),(21822,22,43),(0x5b5d9,22,53),(13080,23,43),(0x4f771,24,35),(0x4020d,24,48),(0x60b85,24,50),(0x26afb,24,56),(0x3ee0c,24,57),(4010,26,43),(93773,31,32),(0x5b5f2,31,52),(49655,31,55),(0x58bc6,32,52),(48961,32,57),(0x87b8e,33,35),(9124,33,43),(0x22fdf,34,51),(0xb765b,35,51),(0x318c8,35,52),(0xbe1ad,35,55),(0x27a93,35,57),(84758,43,48),(44021,43,52),(7980,43,55),(88786,43,57),(0x13c223,44,57),(0xa019d,45,46),(0x73006,45,48),(0x91b83,45,50),(43214,45,52),(51722,45,56),(0xb2e49,46,53),(26118,47,57),(0xd1aa1,48,48),(0x1f1f63,48,50),(0xae2b5,48,51),(0x70baf,48,52),(0x1ec0a9,48,55),(61832,49,57),(0x30fea,50,50),(0x47ee4,50,51),(86672,50,55),(0xb07e2,51,52),(23884,51,56),(0x1e6980,51,57),(0x47d64,52,53),(0x1aee17,53,55),(59127,53,56),(0x25e23,53,57),(0x1909b,56,56),(0x1affd,56,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x29a40,![1,2,-1,0,-1,0,0,2,1,2,-1,-4,-1]),(51681,![1,-1,1,0,0,-1,1,2,2,0,-4,2,0]),(0x1d4e3,![0,3,0,0,1,-1,4,-3,-1,1,-1,1,1])]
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
theorem conclusion : AffineWireTree.Solves t2740 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2740

namespace W113Vega13.C08.N2744
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2744
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2744.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x603d5765f3d1bfdba8b395ca,0x1010010201111,[.raw 2 0x1df7f55 23 0x2932d082b032a281f28160a1528120a1002ac11013602]⟩,⟨2,0x9db78e48929da0079c5ec388,0x2011010000111,[.raw 2 0x3d77fd5 12 0x13a02013b01370135020308]⟩,⟨2,0xed61e3b31a6a60344b12f48,0x1010010200111,[.raw 2 0x1df7fd5 11 0x192d012b012a1907012c02]⟩,⟨2,0x1a6ecc8163bc9adb660ea334,0x102101110000,[.raw 2 0x37dd5ff 6 0x13602013902]⟩,⟨2,0x4677b873ce4365bc229a5df4,0x102101111000,[.raw 2 0x37dd57f 6 0x12c02013a02]⟩,⟨2,0x2ff3130596c74d396de669ae,0x201101110000,[.raw 2 0x3f5d5ff 8 0x136020138020204]⟩,⟨2,0x185fe8973651fe47ce501146,0x101101210000,[.raw 2 0x375ddff 23 0x1360202932d082b032a281f28160a1528120a1002ac11]⟩,⟨2,0x51cf72c37bdf0b66e83b5260,0x120101111000,[.raw 2 0x37dd57f 23 0x53805350a330532052d052c0420041c02121913013a02]⟩,⟨2,0xb45e7e3048f80adbdb0b0daa,0x111021000011,[.raw 2 0x357dff5 40 0x12f0202c53805bc3502c53205bc30192d1d2b0e2a02a21f04ba180a17018c110a1001960f10e61b]⟩,⟨2,0x34007f3b07acb8525122bca4,0x2101100111000,[.raw 2 0x375f57f 10 0x13702013b0139013506]⟩,⟨2,0xe1fecb08085a1a766e1b4ec6,0x110201000111,[.raw 2 0x35fdfd5 35 0x13b0264385537643555340f3314321430018c2e01dc2c062b0180180c173a1403b31b]⟩,⟨2,0xa74bd24693507ff1ca494bf8,0x1001010121101,[.raw 2 0x1f7775d 31 0x5380a3505310f2f022b1423061f021a10180e1602120c11040e371b013302]⟩,⟨2,0x6318568ff14b1f3b5c2a9dd8,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0xafa54a20849765a59700f61c,0x1000120111100,[.raw 2 0x1fdf55f 40 0x2c53805bc3502c53205bc30192d1d2b0e2a02a21f04ba180a17018c110a1001960f10e61b012f02]⟩,⟨2,0xdc7db1dbb6aa5ac9e25e1e6,0x1001210111000,[.raw 2 0x1f7757f 35 0x64385537643555340f3314321430018c2e01dc2c062b0180180c173a1403b31b013b02]⟩,⟨2,0x5658536cb015527122e8ab24,0x1121001010011,[.raw 2 0x177ddf5 27 0xa3a0f3805371933142e012b1e23061d04160e11040e2817013202]⟩,⟨2,0x630d0c3e3eb62f732de2431e,0x110102000111,[.raw 2 0x35dffd5 10 0x13b0201390135012c06]⟩,⟨2,0x8e7e4c0c424030f7a38adbe,0x110102001111,[.raw 2 0x35dff55 10 0x13b0203040135020904]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2744.length) := [(0x637413439cc51e375304ba62,3,38),(0x29be044ce423357ffd00ef5e,3,40),(0x300949996eb16e1bdd7bff36,3,41),(0x12f38d08e2b8e3bc2d603b5a,13,48),(0x4ceee91718e19aa11756c14a,13,56),(0x22964b5292cc241e3beac10c,14,31),(0xccaaf317fed04dda81cf6ea2,14,56),(0x28227023a73a0f766342b7e4,14,59),(0x1e9eaa3a9208d4cd373ff1b44,15,48),(0xd29e295525c344ffb55de6a2,15,56),(0x2e61bfeb77bc1203ac7f2110,17,17),(0x9f632317608cb192a13d70ec,17,24),(0x52cf3c7ba0efcef3510cef08,17,48),(0xaa8ac6dfdc484c736322ea56,17,56),(0x14054a5bb16232612e481c0c,18,43),(0x2a778790a76041d9ea547ccd8,18,44),(0x145620ad29b9d5978606ba8e6,18,47),(0x1f17aab2b91d467113ed4dd5a,18,51),(0xb744da8b734f420711c20ad6,18,52),(0x88163837453dfde86e99263c,18,56),(0x1523ba215495b32260884116,19,48),(0xf8bbcb1eb86eee06a33c100,20,43),(0x8e2faab6d2dd401c97e1a97e,20,50),(0x5061fbf2b9586bfc13de4c6,22,43),(0x2c2db2946170eb94b156670a2,22,45),(0x1ed6166c76a927cee6bf1ddd8,22,46),(0x2a9154779278f9d47970074f4,22,51),(0x7304ef5e036578ae21d803f8,23,54),(0x273888c465a010476b4614bc,24,24),(0x2368a0124afbd295a045a5df2,24,50),(0x132345515d64b639e29000c5c,24,53),(0x13481b6f0f3334446038507a6,24,55),(0x229e3942b6cc1f4a8b256e6c,25,29),(0x15e2500962f8dde86109072f0,25,46),(0x35a365f4d84a584474bd9054,26,32),(0x226b16fb6be49adb8b1e56a8,26,45),(0x7fddb12651039627d9b2e604,26,53),(0x635ccb0757129245f30a2586,26,56),(0xba9a57f2bba52cd579010aa,27,50),(0xdc4b95c3a21c6e3158c992ac,27,53),(0x1d6080d564193016b416cb414,29,53),(0x6b3db38e59b71d5f368d0,30,32),(0x14ce3325142b6303edcea7754,30,35),(0x406fb666fd58c57be645de40,30,54),(0x5ed251d30c077d4cdccc1b1c,31,32),(0xd48088edfe7e1fcafd334ff6,31,54),(0x1d60e129b6865d5bdb4eb06,31,55),(0x32aa669fe430506b9f9908d9e,31,56),(0x2e4c710aec93109c7e84570,32,43),(0x6bc6303b657825426eba2006,32,48),(0x1db1e99dd8b4d552029914da0,32,51),(0x237dab2a1770c28bd799760b2,32,52),(0x24cd08852004670d012dca274,33,51),(0x2a76130669537db0c013c68e,38,53),(0x283281ea7f16fd31e52f675,40,43),(0x385275247c410024654ef64,40,44),(0x109466b88ef4097eec9478f,40,52),(0x1bee13c2e1b751a6c1d6826e,40,53),(0x2a276dd7e550e6a9ae9117a,40,56),(0x13ca7596b4ab0c1773a9358,42,43),(0xf6878801d63bb6d60641395,42,47),(0x1354456bc7f61799b67202ed,42,51),(0x951a7de97da9d76eee73d25,42,52),(0x75e75d1bba584b250089473,42,56),(0x2a42dc9fc6866f19bbc98e7,43,43),(0x3ea6cda638dc492a4840819b,43,45),(0x104f44be3a5328d6dcf5a552,43,46),(0x1090df37cd9c878db55b8aa,43,51),(0xa08aa794d9cb64ec847a214,43,55),(0x2f974c0904c3100fe52f5da8,43,56),(0xd92d5111b950ca5275e19fd7,46,46),(0x23dd9850ae6286fc577df5520,48,48),(0x4b2c478975d3f9547273be26f,50,50),(0x3c90f037c2eaca31bee8349c2,53,55)]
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
theorem conclusion : AffineWireTree.Solves t2744 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2744

namespace W113Vega13.C08.N2745
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2745
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2745.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x3131dfc9db542ba39f7208bc,0x102101111000,[.raw 2 0x37dd57f 6 0x12c02013a02]⟩,⟨2,0x103376ff48c467b96a0d1086,0x101101210000,[.raw 2 0x375ddff 23 0x1360202932d082b032a281f28160a1528120a1002ac11]⟩,⟨2,0x7e1d2f7b6d479faf6b38b7a,0x120101111000,[.raw 2 0x37dd57f 23 0x53805350a330532052d052c0420041c02121913013a02]⟩,⟨2,0x62f5a4fb154c0f7478b48f6,0x1210010001111,[.raw 2 0x1df7f55 8 0x138020204013602]⟩,⟨2,0x2753bc85b640ccb65a540024,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13a02012c02]⟩,⟨2,0x245f7267775ffb180c9c5d2a,0x1010010201111,[.raw 2 0x1df7f55 23 0x2932d082b032a281f28160a1528120a1002ac11013602]⟩,⟨2,0xad961bd61a2af397e9bf730,0x1001010120001,[.raw 2 0x1f777fd 15 0x193b012b012a190701330203020206]⟩,⟨2,0x10d18d979a05c6fe61667358,0x1021010000111,[.raw 2 0x1f77fd5 23 0x13a02053805350a330532052d052c0420041c02121913]⟩,⟨2,0xde976e6206aa99444b71b12,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0x3db591f7782883a2eb157a96,0x1001020111000,[.raw 2 0x1f7f57f 19 0x13b021935012b012a0a210a1f141b0a104b0f]⟩,⟨2,0x1c9dd729280f440732a9de8,0x1001010121101,[.raw 2 0x1f7775d 25 0xa3b0f320531012b081a0217021602120611080e2315013302]⟩,⟨2,0x8e923980024b9f58413604a,0x1000120111100,[.raw 2 0x1fdf55f 40 0x2c53805bc3502c53205bc30192d1d2b0e2a02a21f04ba180a17018c110a1001960f10e61b012f02]⟩,⟨2,0x20ed7eda91d6c7323c606b4c,0x110121000111,[.raw 2 0x35ddfd5 19 0x1935012b012a0a210a1f141b0a104b0f013b02]⟩,⟨2,0xa429e128704ea0bd7336854,0x111021000011,[.raw 2 0x357dff5 40 0x12f0202c53805bc3502c53205bc30192d1d2b0e2a02a21f04ba180a17018c110a1001960f10e61b]⟩,⟨2,0x22a87ca90b05a2d89581bdae,0x110101020011,[.raw 2 0x35ddff5 37 0x1963806b93301962e1b2b0f2a02294b27019624018c213c1f5a1c5a130af819013b020204]⟩,⟨2,0x84a4d2e5f5e2119a6126832,0x110101020111,[.raw 2 0x35ddfd5 29 0x2c53301af30142b132a062601be214620461b3c1a460e06b915013b02]⟩,⟨2,0x4ab821209ee74fd1e0b1e3c,0x1121001010011,[.raw 2 0x177ddf5 27 0xa3a0f3805371933142e012b1e23061d04160e11040e2817013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2745.length) := [(0xbb43065ac68467827588568,3,40),(0xfe1a2ee97e369327974c83c,3,43),(0xc4f2c1580836338b36ed418,13,48),(0x43ab3462cdd32822cb3531c,13,56),(0x28d3dd8a415d539319fbd0f8,14,14),(0xa5a26ae2626bfb3ab2d57f4,14,31),(0x4bb719755d799125ffc12b26,14,48),(0x264b536e82616415947cb5f8,15,48),(0xf5b652617e3b1d0e729d51e,16,53),(0x22c61419e3f058fd70285530,17,17),(0x1c6bd98f781c849291ea7364,17,24),(0x51d4ffd54d1703d4311efa0,17,31),(0x2b2811fe46a36e728e6076a8,17,48),(0xaf9392fe7c0a90c404b99ec,17,53),(0x1642766b5e9f980e489c7b0c,18,31),(0x8f6206faebbbd8250c6756fc,18,44),(0x24146ad4d764204f48c7f6f8,18,51),(0x796785949e37e2c3e16d6f06,18,52),(0x4d13a968f5813d967e50b9aa,18,53),(0x473f70e716899698693f17c4,18,56),(0x274c5724d9ea0e5d60aea5d6,19,48),(0x157813b367bcdd4dc07663e4,19,56),(0x777c27e44c2850119d63f6e6,20,45),(0x333f83f91be9d4773289fd00,21,29),(0x235f5e3415e76de48b0b27c4,21,46),(0x2e941335da770868054c36a,21,48),(0x215247930fba0d2d1a6da5d0,21,58),(0xb37de85b80e69dcc68e4802,22,43),(0x10e8dceaffe79c601cdead39a,22,45),(0x161d38c1f167176fa1fc9be,22,46),(0x3c86d083c48ab256aec06dae,22,51),(0x3a2c72ae9e04262a7c9d3018,24,53),(0x1b0103ad1793d918cb287348,25,46),(0x29eb9e09b3723284feb9bfa2,25,56),(0x336aa4125fd197e3d8fb502a,26,53),(0x3129355d777538337b52f330,26,55),(0x1247edf44c21dada963eb8ae,26,56),(0x2e019fba0b438ef4c6e5ccd0,27,46),(0x23224a8d3b0009b102518c6c,27,50),(0x13a2afe0e382da8fab4fe9a4,27,53),(0xa8a8a4d46bfdd361f66cc22,28,53),(0x99cd0a4fe904f4580e3a1588,29,35),(0x96ed92b123314cfd1e33236,30,50),(0x1e0290a8b2510ad499eff38c,30,56),(0x4103cccd898f0ce19b53524c,31,32),(0x543154312bc9ab82e5de36a,31,42),(0x2a88207c2b114f9e0db4fd80,31,46),(0x4175378f40ddd62cf81a50f8,31,51),(0x46e5aabf41fff797dff01486,31,55),(0x9c2bcaa720b250f141a097be,31,56),(0x4c41c31cfe8f2ae371f7672,32,43),(0x46c811095603777d0735b26c,32,48),(0x27967c1a90ab5ff3b70ee99e,32,51),(0x6c044eae269425cdc99a85dc,32,52),(0x929039e82be6731a0dac5a5c,33,51),(0xfe406129de70296fc82cfe0,33,53),(0x2f35bb8d662976c14c74f984,33,56),(0x2de241d9d09cef429f23036,35,43),(0xf7da156ec5c383a42492b9,38,53),(0xe1ebabaf001a9a8b47bee0,39,50),(0x47f50649faff25424bd4e6a,40,44),(0xc8bfccbfe58259d0eeef5ab,42,46),(0x1dce4e8aa2f0ea490b0d50b,42,51),(0x6d80459e0c1742f0c3e271,43,43),(0xc13f7daeaa628b936085c4b,43,45),(0x1971ee9b8f639da1872cdd27,43,46),(0xfb72f1106417e42f7c80f12,43,55),(0x43acbd69032d0c54530e948,43,56),(0x17deba7ca15cc3069d7be0c,43,57),(0xa659385e0af03b0e7835a63,43,59),(0xae71a14f7c33010513896663,50,50),(0x1f5f999f85faf763dcbd8a79,53,55),(0x12a02ce4109d80c143f57abb,56,56),(0x2430a1d0633a50aa025014b7,58,58),(0x158d59e2873ad182bae4bc8b,59,59)]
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
theorem conclusion : AffineWireTree.Solves t2745 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2745

namespace W113Vega13.C08.N2746
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2746
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2746.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x23b430bd4c01c56a425638,0x100102111100,[.raw 2 0x37df55f 8 0x13a020204012e02]⟩,⟨2,0x13753e44c53bf17355cdfc,0x100102111000,[.raw 2 0x37df57f 8 0x13a02012e020204]⟩,⟨2,0x1d0ad88c70a82048a7f72,0x100101211000,[.raw 2 0x37ddd7f 29 0x13a02192d082b022a012602de220a1d0a1a0a1646154614460e039017]⟩,⟨2,0x822d7e46924d05957d188,0x1012010001111,[.raw 2 0x1df7f55 6 0x13902013602]⟩,⟨2,0x86f4c3b2a27cf8992f5f0,0x1210010001111,[.raw 2 0x1df7f55 8 0x138020204013602]⟩,⟨2,0x32d8c75441c96a675baff0,0x1011010002111,[.raw 2 0x1d77fd5 6 0x13902013a02]⟩,⟨2,0x2d84e1f13e24b62c18a4,0x1001010121101,[.raw 2 0x1f7775d 33 0x1af3a19351931192f0b2b01260a1f141a5a1864160a121411500e02ac1b013302]⟩,⟨2,0x4fbae8df927fc4e5aa378e,0x1000120111100,[.raw 2 0x1fdf55f 40 0x2c53805bc3502c53205bc30192d1d2b0e2a02a21f04ba180a17018c110a1001960f10e61b012f02]⟩,⟨2,0x2f4b9b611bfe3ef1d89282,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0x1117c21771bd1d5e5c4890,0x1011010200111,[.raw 2 0x1d77fd5 29 0x192d082b022a012602de220a1d0a1a0a1646154614460e039017013a02]⟩,⟨2,0x181bbbb6a58c4b7bbc7192,0x111021000011,[.raw 2 0x357dff5 40 0x12f0202c53805bc3502c53205bc30192d1d2b0e2a02a21f04ba180a17018c110a1001960f10e61b]⟩,⟨2,0xcf5313484bd743eb2123e,0x110120000111,[.raw 2 0x35dffd5 12 0x13402020401390135012c06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2746.length) := [(0x286e79672646b570ea1eec,14,31),(0x4a71d6ac78f33adc18c6ea,14,52),(0xa86f9a79a79ffaa85e6c0,14,56),(0x55eb6096284253494cfba0,15,48),(0x23b5c5b25c90b53db91f0,16,43),(0x515562c524a2e7a4ac9ab4,17,31),(0x26e76e7cc2a2928cd25e9c,17,53),(0x15a518bf3df9b9303d38cc,18,24),(0x607c2abed8b1733ac69ba4,18,47),(0x175039b929411964c98c8,20,43),(0x344f917387327621d8ca,20,45),(0x8ef7839162d0c767186d4,20,48),(0x11c796f155a3588dacd150,20,50),(0x8d5c8c6af74becea4b2f52,22,47),(0x217e28d2b05b5670a2590,23,43),(0xa12b186aa1ac449f9627c,24,24),(0x6d11ff1b674c4aa5752e38,24,46),(0x99e06a7e4985ba85689c7e,24,48),(0x1e4ce4df6f41428ea3042a,24,50),(0x2a87f2b0a16bbc0372d9f0,24,55),(0x2fc4def849903fb9041804,24,56),(0x40b1f9b898b183e0ea012,24,57),(0x20d6af063e0be50c30f006,25,46),(0x254b29c0edcfc7bef6fe8e,25,50),(0xae541f3dc9a424208cec4c,26,46),(0x94eb2408dfcb94c980f37a,26,48),(0x180138b3b8c0ef51526a10,26,50),(0x65e9d804ec862a2b05969c,26,55),(0x8d7c265a9b64b719dea98,26,57),(0x1355f0b8f57652f4f8244,28,43),(0x1f7a1fe693737f8c2d386,29,43),(0x17660379eee9480d41df7a,29,46),(0x4e784732420b6c7a3d8064,29,48),(0x26605f9b26a2475aa88e96,29,53),(0x1d64494eb34c57964275be,29,58),(0x26861d40d8a76a2fa2f8e,30,43),(0x4376b2aac7dad114d3294a,30,52),(0x319f3b77b3b15abe57ac40,30,56),(0xfe2cbbc8aaa6c5fb2c228,31,32),(0x16e162eb9252adfbd92360,31,51),(0xe884186b16724364f6f2e,31,52),(0x3f19e0e1dfe8cc2595bdea,31,55),(0x5cff0c697d8f2122696dc,31,56),(0x94a67e4e174dae41010e26,32,48),(0x7287ce34491223cd310a58,32,58),(0x28939e2a54b2885da732,33,43),(0xe153c3433961430959394,33,51),(0x4894c27d7d5b49c43cbbe0,33,52),(0x4d40d64f9ab5d3492105d6,36,51),(0x98d4d4ace75408d0ffd17,38,50),(0x49974e7f461ece23a3115,38,53),(0x691f636a336e82f1a4738,38,56),(0x1507b78ba0934dbd3ebd0b,38,58),(0xd7f8db98c38b81f8b07fc,39,43),(0x23dbc26ec5cf555361ea392,39,50),(0x1060212df3067fedc4dfa,40,43),(0x4d9cd7d438e659e1df34,40,53),(0x36b7f2b310235c5d6520d,40,58),(0x279d1a2bf4efc173a3c2,41,43),(0xb3320adeb377f573587a1,41,48),(0x173e73db4ab57ff3394eb,42,51),(0x6e78be0bfcfc5fa1bf3a,42,53),(0x1f83c99ea52a2e7b0fe9a,42,58),(0x5aa877a77cd328401cf9,43,43),(0xd40cc7f00efbf24eda653,43,56),(0x4bf69ae368aebfe7a721d,43,58),(0x207691e07e3881cedadf99,44,50),(0x5ae7aced55310293ac6f72,45,51),(0x1031be18e7c1ced1b7d3d41,45,57),(0x13c4143b761b3b70f20da37,46,47),(0xfcc8c735568cd47f6baef5,46,51),(0x4900b6d0cd4e5c4de09804,46,54),(0x1634bab3b15ca2081a68c5,47,56),(0x80933cf9e6618bc428860a,48,48),(0x335a2a09a068a5589e5d5,49,56),(0xa25ff77bc5bf0d7ae12382,50,51),(0x4dae6684d3943cdd878b83,51,56),(0x48a8b8cb22bc431010cf,52,56),(0x9ce79427417fc7c1bc941f,55,58),(0x4c61e6277af929d89d9554,56,56)]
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
theorem conclusion : AffineWireTree.Solves t2746 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2746

namespace W113Vega13.C08.N2747
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2747
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2747.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0xa211f3ed6ab8cd86e5d76c,0x100102111100,[.raw 2 0x37df55f 10 0x1390203020206012e02]⟩,⟨2,0x22062d964bad89c57adfbc,0x100102111000,[.raw 2 0x37df57f 10 0x139020304012e020204]⟩,⟨2,0x3361b2f4345d17ad8ae80e,0x200101110000,[.raw 2 0x3fdd5ff 10 0x1390201380209020206]⟩,⟨2,0x13fda1ac10fede811875d96,0x1000120111100,[.raw 2 0x1fdf55f 40 0x2c53805bc3502c53205bc30192d1d2b0e2a02a21f04ba180a17018c110a1001960f10e61b012f02]⟩,⟨2,0x23e33713c1fe7dc7a148d2,0x1210010001111,[.raw 2 0x1df7f55 8 0x138020204013602]⟩,⟨2,0xdd0e4e4a8276ea72ee982,0x1001010121101,[.raw 2 0x1f7775d 31 0x5380a3505310f2f022b1423061f021a10180e1602120c11040e371b013302]⟩,⟨2,0x9139a5f8188f195f7fc14e,0x111021000011,[.raw 2 0x357dff5 40 0x12f0202c53805bc3502c53205bc30192d1d2b0e2a02a21f04ba180a17018c110a1001960f10e61b]⟩,⟨2,0x1ed43f68aee9e5c731e85a,0x1011010021111,[.raw 2 0x1d77f55 21 0x1933012b02210c180c160a0e020d32031e11013902]⟩,⟨2,0x1c4a4b60c6ee525988739a,0x1011012001111,[.raw 2 0x1d77f55 10 0x12e0203020206013902]⟩,⟨2,0x769586cc9d4a8391b56826,0x1011010201111,[.raw 2 0x1d77f55 20 0x12902260a210a1f0a1a4c160a1301a50f013902]⟩,⟨2,0x2cc5820dcd7c6870583faa,0x1211010001111,[.raw 2 0x1d77f55 10 0x1380209020206013902]⟩,⟨2,0x10469b281d2f7ba3e179be6,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0x56cea57efbafae4ba56a1a,0x1011010200111,[.raw 2 0x1d77fd5 29 0x1933082b022a012602de220a1a141646154614460e0390150139020304]⟩,⟨2,0x2b3af2bbbdfae9482d8cc4,0x110120000111,[.raw 2 0x35dffd5 12 0x13402020401350209020306]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2747.length) := [(0x256782ac956a6cfb2f41d4,3,28),(0xab681589d15fc495998d4a,3,38),(0x57102f811d6282d3436956,3,40),(0x15c07bac4737d47de45af9c,12,24),(0x108374d8be4533d6c4b32a0,14,31),(0x1297316989292eb60b6d4ac,14,46),(0xc4613603171a89d3fb7910,14,52),(0x1ad5ca2433043a9653fb61e,14,56),(0x28c7fc8797035c735f473e0,15,48),(0xbe1a7ecc8e102ebc17ad6,16,43),(0x178fd8cf258d6277ec79a90,17,31),(0x49b98b095b1247eb7727e5c,17,57),(0x9200b7f3a5d65425172b84,18,24),(0x1c7fb4312035475c8a3fc,18,43),(0x1b270b5f0c0d97e87330282,18,47),(0x3a661a7b402c7abb2a000c,18,51),(0x6ff71308a9793dcf3263bc,18,57),(0x1d76f0f0ccecfe19ffb6034,20,45),(0x87c4f4c6aca2ad94a7e844,20,48),(0xb311d4692ee8b4eed0c100,20,53),(0x202d1b4ae480e24479c874,21,46),(0xfb027f3d039580b13214de,22,47),(0x3bf97d4677bd5c25037424,24,24),(0x1904fe073244d74a3a8ac,24,36),(0x1cb948bc87a562f68085b9c,24,46),(0x1c550310745817b2600ecce,24,48),(0x1c1de7bd5274c830c8eb5ca,24,50),(0x17b83ac8829db077b62edc,24,53),(0x1357263bed09bb0951a2138,24,56),(0x4701748841022f0aad9064,25,29),(0x4f5aad0f09a3b9c09a2bac,25,46),(0x2d2c91c292c495106cecbf0,26,46),(0x27b20f6dfb7159d41e694b4,26,48),(0x1222896054a177723d28dd0,26,55),(0x337c6ff393515357cdb66,28,43),(0x648f59def8effb5c543a40,28,57),(0x7bbe53d69de68181ea70a4,29,31),(0x122ed33414bc97b2fc42fb2,29,46),(0x2e660abea8b8c8818a3cc7e,29,48),(0x3a7d62698ec106bbfa998a,29,53),(0x2444a730c149a8ef8abc426,29,57),(0xd917e3d64c07c7fd85268,30,43),(0x159c1fd2fd9e85383f26df8,30,50),(0x15d026ce811e40c17861f90,30,52),(0x57d6945854d7cf675595f0,31,32),(0x199cae12fa3bc465db71e,31,42),(0x280a24935ffbb614a3696,31,43),(0x44e091bc6f2ff96b7b8028,31,52),(0x101109084db72b7a6fca796,31,55),(0xbe911e0a01e8f55dfb4a18,31,56),(0x39822a28ded7c1370d9842,32,51),(0x9eae3b194ecdcb01651136,32,56),(0x1afcb29c5dcd2d0700eea,33,43),(0x116cad33b26f830ae39b9c8,33,48),(0x49eb6013ed3ccd8f4aa896,33,51),(0x6658d245c087ea01cefcec,33,56),(0x16875a814d7f03400c6672,38,48),(0x60815accf4df6c1d8b0a8,38,50),(0xd0a492d996de1c2c2a810,38,53),(0x4a54fc2648c1f42cd7086,38,56),(0x42fd50c0f41aa57de07a35,39,43),(0x6b7fca6bd2ce77e85451e60,39,50),(0x58b49a57fff7b78dfa7cf,40,43),(0x12c0f29166ece3de27857,41,43),(0x1e1492c5679a3a39c88e,42,43),(0x5176bb30ac4ea4915c64a,42,47),(0x1e195d5164d97c9944202,42,51),(0x176d81f976eee818ccd19,43,43),(0x6711cc157b09dd441230d,43,52),(0x246204187657a2fc5c2d2a,43,56),(0x3c3906ab240adec3d207ed4,46,47),(0x4ba4c913a8a7e05cd2d9071,46,51),(0x1c7dac4c0a19aa1352f6ea8,48,48),(0xa4743ce92ffa03e960daa5,49,56),(0x62e82e4130dfea78ae905bf,50,51),(0x3c7695361e440c4ce9e54f7,51,56),(0x10a8ff1f83d231c06b2da60,53,55),(0x16ba91a59008df616d97cfd,56,56)]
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
theorem conclusion : AffineWireTree.Solves t2747 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2747

namespace W113Vega13.C08.N2751
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2751
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2751.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x31f30,0x102101111000,[.raw 2 0x37dd57f 6 0x12c02013502]⟩,⟨2,0x30656,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13502012c02]⟩,⟨2,0x26e80,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,42573,0x1000120111100,[.raw 2 0x1fdf55f 10 0x1360224020206012f02]⟩,⟨2,0x1c28c,0x10210000111,[.raw 2 0x3df7fd5 19 0x1370205360533052e052c041204110210140f]⟩,⟨2,27660,0x110121000111,[.raw 2 0x35ddfd5 19 0x1933022b022a141f0a1e0a180a0e4b0f013602]⟩,⟨2,18879,0x110101020111,[.raw 2 0x35ddfd5 29 0x2c53301af30142b132a062601be214620461b3c1a460e06b915013602]⟩,⟨2,5155,0x1010010201110,[.raw 2 0x1df7f57 11 0x12d02192c012b012a1907]⟩,⟨2,0x243ca,0x1001020111000,[.raw 2 0x1f7f57f 19 0x136021933022b022a141f0a1e0a180a0e4b0f]⟩,⟨2,79784,0x1001010121000,[.raw 2 0x1f7777f 29 0x1360202c53301af30142b132a062601be214620461b3c1a460e06b915]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2751.length) := [(4822,0,0),(10202,0,1),(10563,0,2),(9973,0,3),(10121,0,4),(9763,0,5),(10151,0,6),(9984,0,7),(9803,0,8),(10005,0,9),(10191,0,10),(10168,0,11),(10584,0,12),(4848,1,1),(9927,1,2),(10371,1,3),(10209,1,4),(10709,1,5),(10265,1,6),(9412,1,7),(10608,1,8),(10032,1,9),(9389,1,10),(10202,1,11),(9804,1,12),(4449,2,2),(10074,2,3),(9452,2,4),(10437,2,5),(9990,2,6),(10578,2,7),(10406,2,8),(10487,2,9),(10183,2,10),(9836,2,11),(8932,2,12),(4880,3,3),(9950,3,4),(9487,3,5),(9678,3,6),(10728,3,7),(9550,3,8),(10011,3,9),(10687,3,10),(0x8f76e,3,11),(10166,3,12),(0x34fb0c,3,35),(0x34ccd3,3,36),(393,3,42),(0x1e3be,3,43),(4689,4,4),(10114,4,5),(10074,4,6),(10619,4,7),(10116,4,8),(10466,4,9),(10438,4,10),(9939,4,11),(9452,4,12),(4829,5,5),(9184,5,6),(10641,5,7),(9420,5,8),(9783,5,9),(10967,5,10),(9242,5,11),(9952,5,12),(4845,6,6),(10849,6,7),(9281,6,8),(10065,6,9),(10862,6,10),(9807,6,11),(10111,6,12),(4343,7,7),(10733,7,8),(9822,7,9),(8706,7,10),(10877,7,11),(10796,7,12),(4623,8,8),(9828,8,9),(11075,8,10),(9418,8,11),(10044,8,12),(4927,9,9),(9963,9,10),(10098,9,11),(10520,9,12),(4255,10,10),(10793,10,11),(10458,10,12),(4990,11,11),(10093,11,12),(0x467f9f,11,36),(0x23fcd,11,46),(4557,12,12),(0x500b9,12,31),(0x27042,12,48),(0xa1526,12,52),(0x108c75,12,55),(0x2894e,14,53),(6266,16,43),(46125,16,48),(28546,16,52),(42908,17,48),(0x2a37f,17,54),(4612,18,25),(8601,18,36),(15256,18,43),(0x55abd,18,51),(0x22b75,18,54),(2737,19,43),(84881,20,51),(0x28653,22,51),(20043,23,51),(0x22073,23,54),(0x54c51,24,51),(20467,25,29),(0x2dda5,25,53),(15724,25,54),(0x3e8fd,26,54),(93088,28,54),(0x150254,29,35),(4237,29,43),(0x190e7,29,51),(0x2902f,31,51),(0x564d4,33,51),(0x19147,34,36),(89236,34,43),(0x137f27,34,45),(0x43c30,34,50),(0xed2ec,34,52),(0x11d1af,34,54),(0x833e4,34,55),(0x35cf47,35,53),(0x782f2,35,54),(0x5973b,35,55),(0x4fc6a,36,36),(7117,36,43),(0x349bc3,36,44),(41973,36,49),(25675,42,46),(785,43,43),(54864,43,46),(17,43,47),(32191,43,55),(0xa4eef,45,48),(0x953ce,45,50),(0x59653,45,53),(0xc8537,45,54),(0x10d83a,45,55),(54777,46,47),(0xd3f7e,46,55),(14494,48,48),(0x59f9d,48,50),(0x732d7,48,51),(0x4af19,49,55),(0x73e16,50,55),(0x4b16a,51,52),(0x116d9f,51,53),(0x1f87ec,52,53),(0xc2d7d,52,54),(0x1f2fca,53,55),(0x1d303,54,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x1d10e,![2,1,-2,4,-1,0,-1,1,-1,-1,0,3,-1]),(205,![25,4,-40,-18,-18,7,21,16,35,20,-33,4,9]),(755,![18,-12,-40,10,-22,17,7,10,16,17,-1,3,-40]),(226,![0,6,-2,-40,-2,-4,23,-5,8,37,-14,-25,10]),(433,![14,-20,-17,10,-3,-40,30,19,-16,13,-1,37,28]),(1283,![0,17,-9,-19,-10,-25,-23,39,-26,3,40,-21,-12])]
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
theorem conclusion : AffineWireTree.Solves t2751 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2751

namespace W113Vega13.C08.N2752
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2752
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2752.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,91101,0x2100101111000,[.raw 2 0x37dd57f 8 0x137022404013502]⟩,⟨2,4601,0x1000102111100,[.raw 2 0x1fdf55f 8 0x134022404012f02]⟩,⟨2,56664,0x10110201100,[.raw 2 0x3dd7f5f 28 0x132023737053328302d2f052d022b6e230221041a3013160e01aa17]⟩,⟨2,36354,0x20110101100,[.raw 2 0x3fd775f 28 0x132020196377d350293331930062b01280a1d3c163212460e02ac15]⟩,⟨2,0x30c0a,0x1001020111000,[.raw 2 0x1f7f57f 19 0x136021933022b022a141f0a1e0a180a0e4b0f]⟩,⟨2,66893,0x1101001210001,[.raw 2 0x177ddfd 11 0x1937012b012a1907012702]⟩,⟨2,12102,0x1101001210011,[.raw 2 0x177ddf5 28 0x3737053328302d2f052d022b6e230221041a3013160e01aa17013202]⟩,⟨2,0x1b7d2,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,29694,0x1001010121100,[.raw 2 0x1f7775f 31 0x13602020402ac33192e092b042a0a21281f0a1c1e160a131e120a1002de17]⟩,⟨2,70166,0x110101020011,[.raw 2 0x35ddff5 31 0x2ac33192e092b042a0a21281f0a1c1e160a131e120a1002de170136020204]⟩,⟨2,58982,0x1000120111100,[.raw 2 0x1fdf55f 10 0x1360224020206012f02]⟩,⟨2,24246,0x2011010000111,[.raw 2 0x3d77fd5 8 0x135020137022404]⟩,⟨2,0x2a7e7,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13502012c02]⟩,⟨2,62858,0x110121000111,[.raw 2 0x35ddfd5 19 0x1933022b022a141f0a1e0a180a0e4b0f013602]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2752.length) := [(2077,0,0),(3639,0,1),(3170,0,2),(4256,0,3),(4193,0,4),(4380,0,5),(3934,0,6),(3883,0,7),(3957,0,8),(4001,0,9),(3973,0,10),(3932,0,11),(3750,0,12),(2011,1,1),(3536,1,2),(4697,1,3),(3966,1,4),(4687,1,5),(3775,1,6),(3798,1,7),(3694,1,8),(3917,1,9),(3687,1,10),(4006,1,11),(3800,1,12),(2165,2,2),(4009,2,3),(4192,2,4),(3851,2,5),(3922,2,6),(3872,2,7),(3909,2,8),(4021,2,9),(3657,2,10),(4057,2,11),(4483,2,12),(2199,3,3),(3205,3,4),(3502,3,5),(3974,3,6),(4136,3,7),(3768,3,8),(3607,3,9),(4661,3,10),(4054,3,11),(3574,3,12),(0x21ca2b,3,35),(0x4eccec,3,36),(43795,3,43),(0xb63ce,3,45),(0xa4a60,3,47),(0x1a89e6,3,51),(1670,4,4),(3098,4,5),(4394,4,6),(4285,4,7),(4393,4,8),(4096,4,9),(4680,4,10),(4034,4,11),(4103,4,12),(2178,5,5),(4059,5,6),(4126,5,7),(4209,5,8),(4093,5,9),(4047,5,10),(3799,5,11),(3378,5,12),(1876,6,6),(3769,6,7),(3792,6,8),(3861,6,9),(3611,6,10),(3850,6,11),(3971,6,12),(1895,7,7),(3799,7,8),(3861,7,9),(3645,7,10),(3888,7,11),(3940,7,12),(1977,8,8),(3980,8,9),(3430,8,10),(3812,8,11),(3945,8,12),(1999,9,9),(3643,9,10),(3825,9,11),(3906,9,12),(1845,10,10),(3936,10,11),(3942,10,12),(1960,11,11),(3967,11,12),(0x7b4cb,11,46),(0x56cb0,11,52),(2137,12,12),(0xc2d30,12,48),(1507,14,18),(69665,14,29),(11211,14,43),(55219,16,31),(11233,16,43),(0x1af7f,16,50),(0x44539,17,36),(63125,18,25),(19515,18,43),(44921,18,51),(0x6bb2c,19,55),(1030,20,43),(5674,22,43),(68385,22,51),(0x28fa8,22,54),(75322,24,48),(0x32f1e,24,55),(51389,25,53),(0x1cba1,27,46),(0x6723c,27,55),(0x44504,29,35),(14577,29,43),(0x3279f,29,46),(0x3ffab,31,34),(0x4ff15,31,36),(3773,31,43),(0xbc5cd,31,55),(74968,33,36),(0xef101,34,48),(0x7aa6a,34,50),(0x100892,34,51),(0xfe9e7,34,54),(0x78fc7,35,54),(0x24d810,36,44),(0x135e97,36,50),(0x113686,36,51),(0x6489d,36,52),(221,40,43),(1384,42,48),(45011,43,46),(6709,43,47),(14661,43,49),(47607,43,53),(0x86906,44,46),(0x1acf4,44,55),(31286,45,48),(0x2321a3,45,53),(0x34cc0,46,47),(0x235a0,46,54),(0x20238,48,48),(0x1e7bf,48,50),(0xbc372,48,51),(0x5eded,48,52),(0x7461f,48,53),(0x52edd,48,54),(0x6f9a4,50,50),(0x4257f,50,51),(0x136134,50,53),(0x2b246,50,54),(0x4917a,52,53),(0x126280,52,54),(0x22ecb,53,53),(0x8099e,54,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(19145,![3,3,-4,3,-2,4,-1,0,-1,-1,1,0,-4]),(185,![27,32,-39,33,-23,39,-6,1,-8,-6,8,-4,-40]),(0x1b7d7,![3,0,0,1,-1,0,1,1,0,-1,-3,4,3]),(571,![1,2,3,40,8,-37,-5,-1,-22,-22,28,9,5]),(5759,![4,24,17,-18,-40,-18,12,14,11,3,24,2,-3])]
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
theorem conclusion : AffineWireTree.Solves t2752 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2752

namespace W113Vega13.C08.N2757
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2757
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2757.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x1a2b20d03461b122ac94f74,0x210010000111,[.raw 2 0x3df7fd5 8 0x13a02012c020c04]⟩,⟨2,0x1a5d985366b332251a6416,0x110020000111,[.raw 2 0x35fffd5 32 0x13a021e380f3419330532552e282d642c01267824041e0c192618121701af1b]⟩,⟨2,0xb6f19afd7307f1309acee0,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13502012c02]⟩,⟨2,0xaa31979e0a537cad48e4ac,0x110010000121,[.raw 2 0x35f7fdd 10 0x13a020130012e012c06]⟩,⟨2,0x9f8e2d232443879daca58e,0x1010010200111,[.raw 2 0x1df7fd5 11 0x192d012b012a1907012c02]⟩,⟨2,0x8f8d94dd4954631105b65c,0x100102111100,[.raw 2 0x37df55f 12 0x13a0134012c022408012e02]⟩,⟨2,0x62a9c94435002d2a1f9c7a,0x120100111100,[.raw 2 0x37df55f 19 0x1937193419331931012b01263222320f012e02]⟩,⟨2,0xcbfdeb52f452e629c7b1a4,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0x22e166e42b3c933142daee,0x1011021000011,[.raw 2 0x1d7dff5 35 0x12e0202983a37382d34193305302d2d01e12c012b02de246e230220021e541801eb1b]⟩,⟨2,0x3565aca5467951759afb8c,0x1021011000011,[.raw 2 0x1f75ff5 19 0x12e021937193419331931012b01263222320f]⟩,⟨2,0x377d162e7d356ef769728,0x100120111100,[.raw 2 0x37df55f 35 0x2983a37382d34193305302d2d01e12c012b02de246e230220021e541801eb1b012e02]⟩,⟨2,0x8fc73c4f82f47c3bdf7c96,0x110110001210,[.raw 2 0x35d7f77 11 0x139021934012b012a1907]⟩,⟨2,0x86fa90c70eba6994fffb90,0x1000120111100,[.raw 2 0x1fdf55f 31 0x2d3a2d3828341433322d012b02b6245023022002194818021101cd19012f02]⟩,⟨2,0x44e1ef89c7ad8c6e795ee,0x1001121111000,[.raw 2 0x1f5d57f 32 0x1e380f3419330532552e282d642c01267824041e0c192618121701af1b013a02]⟩,⟨2,0x3d10479e27155405a74ef0,0x1000102111100,[.raw 2 0x1fdf55f 8 0x134022404012f02]⟩,⟨2,0x21b6c4f5a6652ece776ab4,0x1001001110201,[.raw 2 0x1f7d5fd 11 0x1934012b012a1907013902]⟩,⟨2,0x5017abf080341a5f50032a,0x110101020010,[.raw 2 0x35ddff7 36 0x1330205a338058a3405a331392b1c2a04260a1f02b61a0284180a1702a216141110cd19]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2757.length) := [(0xcb088152a83c1d9cf3a214,13,46),(0x2c0269a786adea0f2b1d5e,14,46),(0x148c552cb2eca3309bb37a,14,56),(0x2e89b2a0af0fd900a27300,14,58),(0x229c11d29288f6e7fb8def8,15,48),(0x2a9ad029098d4af23dcba,15,51),(0x6bb3268f5d5910921ac416,15,55),(0xd92b26537d16429db665c,16,43),(0x18f9c911bad7e317696d9c8,16,55),(0xa62d871f79d571489e2630,17,17),(0x14af5cb69e745a18c7ffc3e,17,48),(0xe6c9c4ea7afecb42455208,18,18),(0x573cbb7ad56c17488386a8,18,19),(0x1cd5f51689adca46ed10372,18,44),(0xe080c90591a3c75e037aec,20,25),(0x872efd4a7fe61a493675c8,20,30),(0x29ab5b3cf1ce93efca9e5ae,20,45),(0x4aa0f4c356789a0d09710c,20,50),(0x36a440c6fa34cd02b60e8c,21,24),(0x483ca01aea52f16d5e19e8,21,25),(0xc86f2484ce1e5f468384fc,21,57),(0x1a5f9ddf5e3a14dac7b0cc,23,24),(0xa7a8e1a76a961fb5b89c0,23,25),(0xc88138597fda2eab7c4c72,23,44),(0x11c05d5b6fc2abda7381f9a,24,50),(0x10ef9780ad65fee5a210588,24,52),(0x3e715f02bf712ef98f2f4,25,29),(0x5de83b66c14079e57c710,25,40),(0x4d2635b576fd301bb4f3a,25,42),(0x4f5be503cba6b15e0f1ec2,25,43),(0x23333980676e7babbc06526,26,45),(0x1e5bd4adf6cf2c5330bf14a,26,51),(0xb0cff9bae4555326e4fa0a,27,45),(0x224af82bb6b5b777b86989a,27,46),(0x479fbd5780cf773c8f5a3e,29,45),(0x14536e796517a079ee9a19e,30,50),(0x497466edf44a47c0e30356,30,51),(0xb9ebf6cbcd3fc3570db8,31,38),(0xc38955f1b63845b9b12222,31,47),(0x224af82bb6b5b777b86989a,32,44),(0xe5a49e9b92bf7101f3134c,32,51),(0x6b2b249c1e81204c227370,33,34),(0x14007098ad83fc640677d16,33,45),(0x23e2f50de34e8de4d4f3ad4,33,51),(0x1eea06031087e306c81ffc,34,43),(0x71b7658858b6d326adc76,35,41),(0x16cea0a683cbc9548bb1e2,35,42),(0x114769da3745c4fdbd375c,38,45),(0xd280991f56e377d0d5280,38,48),(0x318c14a06858e8ef9f5e2d,38,50),(0x38a5fdea454061b8751cd,38,52),(0x1ec6fa10040d87181c5bd3,38,57),(0x20382ba01c007d11b169cf,38,58),(0x2d5f4bb19a9cbec5fbffdc,39,43),(0x993dc009f5566d293f087,40,43),(0x50560134221cff35b6b823,40,46),(0xee26d04780475d5e8e8a4,40,54),(0x291ec2dd1abf0de883b965,40,55),(0x125bf54fa2b5fad5296324,40,58),(0x1fd221899b891a9f968315,41,45),(0x7e00bd900bbfe31a2d6be,41,48),(0x23e8ed1f1f12955f1971a9,41,50),(0x16cf8e6101db3dab3864d1,41,51),(0x1a6260b208adc981b62a2f,41,52),(0x1c4a5539997173e3a093b,42,44),(0x737efc984f606062837e9,42,45),(0x4aaae0219b82103bfe2ac6,42,51),(0x13ab4cd583b4cf31e500a5,42,57),(0x19c37f788fc82c3398ea86,43,44),(0x24a28b01de7101ff119f5a,43,45),(0x10d7d4680359afbdeb9a58,43,50),(0x18a0885daf6fe4339b79c4,43,51),(0x4364db853ccbc56c2e871b,43,55),(0x697b9751c17c9a5f972a9c,43,57),(0x34970dc870f5f1c377922ef,50,50)]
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
theorem conclusion : AffineWireTree.Solves t2757 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2757

namespace W113Vega13.C08.N2758
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2758
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2758.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x2e5af,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13502012c02]⟩,⟨2,94531,0x111012000011,[.raw 2 0x3577ff5 8 0x12f020134022404]⟩,⟨2,0x1ee15,0x110210000111,[.raw 2 0x35f7fd5 11 0x1939012b012a1907013a02]⟩,⟨2,91080,0x1000102111100,[.raw 2 0x1fdf55f 8 0x134022404012f02]⟩,⟨2,24723,0x1021011000011,[.raw 2 0x1f75ff5 19 0x12e021937193419331931012b01263222320f]⟩,⟨2,92264,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0x27b2b,0x120100111100,[.raw 2 0x37df55f 19 0x1937193419331931012b01263222320f012e02]⟩,⟨2,0x1ac78,0x110210001110,[.raw 2 0x35f7f57 11 0x13902193a012b012a1907]⟩,⟨2,0x19257,0x1001201110001,[.raw 2 0x1f7d5fd 11 0x193a012b012a1907013902]⟩,⟨2,5756,0x110110001210,[.raw 2 0x35d7f77 11 0x139021934012b012a1907]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2758.length) := [(2850,0,0),(5764,0,1),(6370,0,2),(5296,0,3),(6097,0,4),(5543,0,5),(5484,0,6),(4757,0,7),(5493,0,8),(5165,0,9),(5415,0,10),(5872,0,11),(5714,0,12),(2739,1,1),(5044,1,2),(5762,1,3),(5663,1,4),(5639,1,5),(5578,1,6),(5981,1,7),(5575,1,8),(5781,1,9),(5625,1,10),(5446,1,11),(5504,1,12),(2717,2,2),(6950,2,3),(5333,2,4),(5393,2,5),(5894,2,6),(4311,2,7),(5551,2,8),(4521,2,9),(6115,2,10),(6096,2,11),(7372,2,12),(2354,3,3),(5489,3,4),(5507,3,5),(5760,3,6),(5433,3,7),(5555,3,8),(5755,3,9),(5517,3,10),(5342,3,11),(5546,3,12),(78008,3,43),(0x94b7d,3,44),(2839,4,4),(5198,4,5),(5371,4,6),(6046,4,7),(5384,4,8),(5644,4,9),(5738,4,10),(5125,4,11),(5431,4,12),(2746,5,5),(5659,5,6),(6354,5,7),(5586,5,8),(6006,5,9),(5776,5,10),(5209,5,11),(5477,5,12),(2888,6,6),(5293,6,7),(5681,6,8),(5455,6,9),(5705,6,10),(5796,6,11),(5974,6,12),(3397,7,7),(5966,7,8),(6516,7,9),(5032,7,10),(5913,7,11),(3921,7,12),(2813,8,8),(5820,8,9),(5694,8,10),(5433,8,11),(5545,8,12),(3093,9,9),(5426,9,10),(5739,9,11),(4739,9,12),(2746,10,10),(5949,10,11),(5735,10,12),(2493,11,11),(6008,11,12),(0x126835,11,55),(3452,12,12),(32502,13,43),(0x1919b,14,45),(43,14,50),(26564,14,51),(0x29d36,14,57),(12448,16,43),(0x62183,17,45),(36784,17,51),(0x49cf6,24,45),(0x28687,24,48),(0x41e2f,24,50),(0x1eb04,24,55),(0x21e0c,25,35),(1775,25,43),(60042,25,50),(0x32d20,25,51),(0x6278f,25,53),(0xbd165,25,57),(4490,30,43),(71503,30,51),(21536,31,43),(43228,31,51),(0x522f1,31,57),(0x60898,34,35),(0x2a1aa4,34,36),(0x286ee,34,43),(0x16cdce,34,45),(0x7d088,34,48),(0x7f9e0,34,52),(0x4a05b,35,39),(0xa14f2,35,45),(0x18b19f,35,46),(0x1d4a36,35,48),(0x221b00,35,50),(0x136be5,35,51),(0x75d5a,35,53),(0x70160,35,55),(8160,36,38),(0xe13e6,36,44),(0x1452f8,36,51),(0xe3eb8,36,52),(0x2929bb,36,55),(0x64414,36,57),(45936,38,48),(6882,38,55),(25327,39,43),(1180,40,43),(330,43,43),(18715,43,45),(18209,43,47),(21761,43,51),(0x2dc7a,44,44),(0x4b018,44,56),(0x102d44,45,53),(0x2c96e,45,54),(0x2535cd,45,57),(0x99266,47,47),(0xa80c2,47,50),(0xf55a9,47,57),(0xb42de,50,50),(0xd78b1,50,51),(0x25d17,50,52),(41862,50,56),(0xd9d0e,50,57),(0x30f2d,51,52),(0x5d676,51,54),(0x18d7fd,51,57),(0x5033c,52,55),(43804,53,53),(0xe4013,53,54),(0x116172,53,57),(0x4230d,54,57),(21380,55,56),(0xaeb3c,57,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(275,![11,-9,-40,36,-6,1,0,2,2,-8,9,8,16]),(27899,![1,-1,3,1,-1,-1,1,-4,0,-3,1,1,4]),(367,![12,-7,34,7,-7,-9,9,-40,-4,-25,9,6,40]),(2484,![21,-8,5,-8,-24,-25,4,31,-12,10,20,-40,15])]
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
theorem conclusion : AffineWireTree.Solves t2758 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2758

namespace W113Vega13.C08.N2759
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2759
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2759.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,73466,0x102101111000,[.raw 2 0x37dd57f 6 0x12c02013502]⟩,⟨2,0x2fa9e,0x1000102111100,[.raw 2 0x1fdf55f 8 0x134022404012f02]⟩,⟨2,88993,0x111012000011,[.raw 2 0x3577ff5 8 0x12f020134022404]⟩,⟨2,66776,0x120100111100,[.raw 2 0x37df55f 19 0x1937193419331931012b01263222320f012e02]⟩,⟨2,0x2926f,0x1121001010011,[.raw 2 0x177ddf5 23 0x13901380137013501340233012f0222020c0213013202]⟩,⟨2,0x329a5,0x110110001112,[.raw 2 0x35d7f57 35 0x4a637193103f42f152b012801e61f0a1d0a1b141a01d21801dc100a0d08e519013902]⟩,⟨2,21434,0x110110201110,[.raw 2 0x35d7f57 23 0x53705330531052f0a22041e021a021802101413013902]⟩,⟨2,83437,0x1101001210011,[.raw 2 0x177ddf5 12 0x1390130012f020b08013202]⟩,⟨2,94837,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13502012c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2759.length) := [(1436,0,0),(1663,0,1),(1671,0,2),(2576,0,3),(2754,0,4),(2553,0,5),(2552,0,6),(2547,0,7),(2672,0,8),(2785,0,9),(2481,0,10),(2476,0,11),(2376,0,12),(1346,1,1),(2736,1,2),(2627,1,3),(1683,1,4),(2758,1,5),(2599,1,6),(2516,1,7),(2525,1,8),(2390,1,9),(2546,1,10),(2819,1,11),(2649,1,12),(1275,2,2),(2730,2,3),(1761,2,4),(3192,2,5),(2241,2,6),(2338,2,7),(2402,2,8),(1893,2,9),(2582,2,10),(2947,2,11),(3025,2,12),(96632,2,55),(1119,3,3),(2561,3,4),(2044,3,5),(2372,3,6),(2462,3,7),(2348,3,8),(0x18122f,3,9),(2387,3,10),(0x5f0ab0,3,11),(2179,3,12),(0x96690,3,17),(0x11b7bd,3,24),(25371,3,38),(42777,3,43),(0xa3801,3,44),(0xbccb4,3,47),(0xa3fff,3,56),(0x2a63f,3,57),(1509,4,4),(2699,4,5),(2390,4,6),(2473,4,7),(2429,4,8),(2238,4,9),(2587,4,10),(2482,4,11),(2698,4,12),(677,5,5),(2391,5,6),(2756,5,7),(2364,5,8),(2843,5,9),(2546,5,10),(1365,5,11),(1949,5,12),(1326,6,6),(2147,6,7),(2436,6,8),(2537,6,9),(2171,6,10),(2828,6,11),(2338,6,12),(1096,7,7),(2284,7,8),(2023,7,9),(2306,7,10),(2607,7,11),(2579,7,12),(1214,8,8),(2493,8,9),(2203,8,10),(2534,8,11),(2163,8,12),(1260,9,9),(1940,9,10),(3197,9,11),(2264,9,12),(73935,9,43),(1206,10,10),(2385,10,11),(2549,10,12),(911,11,11),(1848,11,12),(0x111cd1,11,48),(0x18b478,11,51),(0x8b3d6,11,52),(0x170a15,11,55),(1121,12,12),(0x4d0c0,12,43),(0x91f7a,12,48),(0x1a477b,12,52),(0x574a9,16,52),(5551,17,52),(0x2b744,18,51),(55762,18,52),(0x1eaaed,24,36),(0x3c673,24,45),(23203,24,46),(0x42c02,24,52),(0x856af,24,55),(70007,24,57),(0x187bc,31,45),(41419,31,51),(0x6dc00,31,55),(45080,32,51),(38359,34,43),(0xa88c6,34,48),(0x5dce6,34,52),(0x58a76e,35,36),(79239,35,43),(0xa67a0,35,48),(34789,35,51),(0x29f78,36,44),(0xc1529,36,47),(0x26f028,36,51),(0xa2da5,36,52),(0x62ffa1,36,55),(48818,38,48),(390,40,43),(3688,42,52),(40372,43,44),(75832,43,47),(35216,43,51),(28325,43,55),(46932,43,56),(28488,43,57),(0x2f165,44,51),(0x4bf88,44,57),(0x6fdd3,45,45),(0x67fe0,45,46),(0xff558,45,55),(0x76715,46,47),(0x7cd36,46,53),(0x1b853,46,56),(0xce2a0,47,51),(0x4fa0a,48,55),(0x431e0,48,56),(0x13cd07,48,57),(0x247e1,49,52),(0xba266,49,55),(9752,51,51),(0x96de6,51,55),(0x5c0d2,51,56),(0x4266e,51,57),(0x12cf5e,52,55),(0xbb269,55,55),(64832,56,56),(48288,56,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(420,![11,28,-29,9,-5,-4,-4,-17,15,40,-11,-8,4]),(957,![4,-9,-26,10,-3,40,-8,-17,-3,-24,-9,35,15]),(0x4a914,![1,4,1,-2,0,-1,0,-2,-2,2,-1,1,3]),(770,![19,-1,-23,0,-16,-1,11,-6,18,40,-18,14,-22]),(1314,![7,1,-13,1,6,-7,-12,-13,6,-4,-2,12,40]),(2128,![11,-11,9,-1,8,13,-40,9,-6,-18,5,-33,2])]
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
theorem conclusion : AffineWireTree.Solves t2759 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2759

namespace W113Vega13.C08.N2761
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2761
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2761.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x30852,0x102101111000,[.raw 2 0x37dd57f 6 0x12c02013502]⟩,⟨2,18116,0x1010210000111,[.raw 2 0x1df7fd5 8 0x135022404012c02]⟩,⟨2,58808,0x1000102111100,[.raw 2 0x1fdf55f 8 0x134022404012f02]⟩,⟨2,50332,0x111012000011,[.raw 2 0x3577ff5 8 0x12f020134022404]⟩,⟨2,0x1c607,0x120100111100,[.raw 2 0x37df55f 19 0x1937193419331931012b01263222320f012e02]⟩,⟨2,0x3a594,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13502012c02]⟩,⟨2,0x37225,0x120110001110,[.raw 2 0x37d7f57 17 0x1390219381934192f012b0128320c190d]⟩,⟨2,61305,0x1021011000011,[.raw 2 0x1f75ff5 19 0x12e021937193419331931012b01263222320f]⟩,⟨2,31646,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2761.length) := [(9786,0,0),(19228,0,1),(18846,0,2),(18561,0,3),(19083,0,4),(18703,0,5),(18695,0,6),(19287,0,7),(18514,0,8),(19023,0,9),(18915,0,10),(18312,0,11),(18629,0,12),(9409,1,1),(17742,1,2),(19305,1,3),(19633,1,4),(19633,1,5),(18613,1,6),(18651,1,7),(19592,1,8),(18685,1,9),(18365,1,10),(18916,1,11),(19045,1,12),(68856,1,43),(9608,2,2),(18130,2,3),(18585,2,4),(18280,2,5),(19557,2,6),(20503,2,7),(18758,2,8),(20384,2,9),(19601,2,10),(16986,2,11),(17831,2,12),(9639,3,3),(19249,3,4),(19737,3,5),(18656,3,6),(18713,3,7),(19229,3,8),(18820,3,9),(18538,3,10),(19371,3,11),(19271,3,12),(0x6e429,3,24),(0x4e5a6,3,34),(0x788c4f,3,35),(0x82d4e,3,44),(0x16f990,3,49),(0x3021c3,3,50),(9377,4,4),(19271,4,5),(18564,4,6),(18706,4,7),(19175,4,8),(18565,4,9),(18738,4,10),(19215,4,11),(19184,4,12),(9898,5,5),(18527,5,6),(17879,5,7),(19498,5,8),(18087,5,9),(18374,5,10),(20327,5,11),(19785,5,12),(9664,6,6),(19410,6,7),(18765,6,8),(19411,6,9),(19344,6,10),(18581,6,11),(18662,6,12),(9288,7,7),(18391,7,8),(18655,7,9),(19506,7,10),(19433,7,11),(18998,7,12),(0x180439,7,56),(9420,8,8),(18548,8,9),(18641,8,10),(19942,8,11),(19581,8,12),(9375,9,9),(19466,9,10),(19429,9,11),(19015,9,12),(9708,10,10),(18369,10,11),(18542,10,12),(9146,11,11),(18797,11,12),(0x136a5e,11,52),(9479,12,12),(0xc0580,12,31),(0x107662,12,36),(0x512c3c,12,52),(0x1f6780,12,57),(13003,13,43),(0xdafee,14,45),(0x5cff4,14,46),(0x89d3c,14,56),(63989,14,57),(14307,15,43),(0x2d705,15,56),(8395,22,43),(0x10b1db,24,35),(0xa33dd,24,36),(0x9d792,24,45),(0x3ea0b,24,46),(16000,24,50),(0x44ece,24,52),(7325,24,55),(13939,25,38),(2812,25,40),(82186,25,51),(0x432ca,25,52),(0x58480,25,53),(0x41d14,25,56),(11382,27,43),(13548,28,43),(0x7a1f3,31,51),(5465,31,53),(91178,32,56),(52521,34,35),(0x2d39cd,34,36),(0xe4698,34,50),(0x1478a0,34,52),(79698,35,43),(0x105eb4,35,45),(0x18e49d,35,46),(0x163b21,35,51),(0xd562c,35,56),(0xd8be7,35,57),(0x18fc6,36,40),(0x39497,36,51),(0x217f24,36,52),(0x15f73a,36,55),(93302,36,56),(658,38,43),(18551,38,56),(67836,38,57),(40317,39,43),(1465,41,43),(93236,43,45),(683,43,56),(7115,43,57),(0xc178e,44,44),(0x110141,45,47),(0x6670e,45,50),(66938,45,53),(0x12091e,45,56),(0x8696b,45,57),(0x72304,46,47),(0x61bd8,46,50),(0x4a3f6,46,53),(0x2322c,48,51),(0x60d62,50,55),(0x5b8e8,50,56),(70719,51,55),(0x61663,51,57),(0x67b67,52,56),(0x6ca2e,52,57),(0x109026,56,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1746,![7,-22,40,-21,-14,-36,18,20,-19,18,23,-24,-19]),(893,![9,11,36,3,-1,-18,4,-29,-15,-25,5,40,18]),(387,![14,-33,-1,21,-12,-10,8,-13,40,-11,7,1,-5])]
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
theorem conclusion : AffineWireTree.Solves t2761 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2761

namespace W113Vega13.C08.N2762
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2762
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2762.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,98543,0x102101111000,[.raw 2 0x37dd57f 6 0x12c02013502]⟩,⟨2,95107,0x121011000011,[.raw 2 0x3775ff5 15 0x12f021938012b0126320c3203190b]⟩,⟨2,444,0x111012000011,[.raw 2 0x3577ff5 8 0x12f020134022404]⟩,⟨2,0x292fd,0x1000102111100,[.raw 2 0x1fdf55f 8 0x134022404012f02]⟩,⟨2,0x240c6,0x1121001010011,[.raw 2 0x177ddf5 14 0x13901350133020b02030a013202]⟩,⟨2,74186,0x120100111100,[.raw 2 0x37df55f 19 0x1937193419331931012b01263222320f012e02]⟩,⟨2,0x1bc5c,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13502012c02]⟩,⟨2,15209,0x110110201110,[.raw 2 0x35d7f57 30 0x1938193719333731322f192c012b161e021d161a0a18201001a019013902]⟩,⟨2,0x33ff6,0x110110001112,[.raw 2 0x35d7f57 35 0x4a637193103f42f152b012801e61f0a1d0a1b141a01d21801dc100a0d08e519013902]⟩,⟨2,73419,0x1101001210011,[.raw 2 0x177ddf5 12 0x1390130012f020b08013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2762.length) := [(2078,0,0),(2963,0,1),(3214,0,2),(3899,0,3),(4387,0,4),(3580,0,5),(4047,0,6),(4042,0,7),(3943,0,8),(4099,0,9),(3879,0,10),(3628,0,11),(3686,0,12),(1693,1,1),(3641,1,2),(3990,1,3),(2614,1,4),(4537,1,5),(3670,1,6),(3459,1,7),(3958,1,8),(3262,1,9),(4416,1,10),(4573,1,11),(4665,1,12),(1637,2,2),(3950,2,3),(2431,2,4),(5408,2,5),(3389,2,6),(2998,2,7),(3958,2,8),(3108,2,9),(3965,2,10),(4938,2,11),(4728,2,12),(1839,3,3),(4023,3,4),(3462,3,5),(3804,3,6),(3780,3,7),(3615,3,8),(3795,3,9),(3644,3,10),(0x410ab3,3,11),(3634,3,12),(0xe4b0e,3,18),(0x264633,3,24),(0xc739d,3,36),(1870,3,42),(55667,3,43),(0x18007f,3,44),(0xe2a99,3,47),(0x91256,3,49),(0x604a3,3,56),(2142,4,4),(4319,4,5),(3998,4,6),(3511,4,7),(3875,4,8),(3747,4,9),(3806,4,10),(4311,4,11),(4147,4,12),(1031,5,5),(3841,5,6),(4762,5,7),(3708,5,8),(4344,5,9),(3791,5,10),(2216,5,11),(2748,5,12),(1901,6,6),(3423,6,7),(3572,6,8),(3538,6,9),(3656,6,10),(4073,6,11),(3941,6,12),(1478,7,7),(3652,7,8),(3104,7,9),(3707,7,10),(4618,7,11),(4364,7,12),(1817,8,8),(3616,8,9),(3684,8,10),(3631,8,11),(3668,8,12),(1557,9,9),(3852,9,10),(4403,9,11),(4324,9,12),(55841,9,43),(1681,10,10),(3699,10,11),(3457,10,12),(1314,11,11),(2880,11,12),(0x3f42bc,11,48),(0x1fa6cc,11,51),(0x7b95b,11,52),(0x13adb2,11,55),(1492,12,12),(0x25e8a,12,43),(0x1aafd,12,52),(0x6e537,12,56),(17884,13,43),(66700,14,48),(0x26e5d,14,52),(3296,16,43),(0x789e4,16,52),(8339,18,43),(92231,18,51),(930,20,43),(0x196c8,24,31),(0x1468e7,24,36),(0x3e8ce,24,45),(0x2c311,24,50),(0x256af,24,55),(0x666b1,24,56),(0x3c9c2,24,57),(0x1a537,25,51),(0x3ea8b,25,52),(88012,30,55),(0x2cb9a,31,45),(0x336ba,31,51),(66151,31,53),(0xb6d37,31,55),(1039,31,56),(0x519d3,32,55),(0xfa2e6,34,36),(99440,34,43),(0x2e2530,35,36),(65228,35,43),(0x23196,35,48),(0x178f4f,36,51),(0x9822a,36,52),(0x2bfcc3,36,55),(0xa0eb9,36,56),(30571,38,48),(106,40,43),(15412,43,44),(44300,43,46),(8113,43,51),(0x95434,44,51),(0x7ee2e,45,45),(0x33a68,45,46),(9038,45,48),(0x7648a,45,53),(0x766f1,45,55),(0x1120c5,45,56),(2875,46,46),(0x1160ea,46,47),(68563,46,53),(0x610f2,46,56),(0x9a363,47,51),(0x21969,48,55),(0x12575e,48,57),(23171,49,55),(0x5466f,51,55),(0x9c303,51,57),(0x2f991,52,55),(0x5f4c4,55,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(74,![5,-40,-31,4,-11,32,-11,-26,0,-31,18,31,34]),(1148,![10,4,-29,2,-9,40,-6,-24,-1,-9,-16,29,11]),(0x5675e,![1,3,0,-2,-1,-1,0,-1,-1,4,-1,0,2]),(0x5672c,![0,1,1,2,1,-1,-1,0,-1,-1,0,0,4]),(148,![5,6,30,-23,-18,21,-40,-6,7,-20,4,-19,-9]),(17993,![0,0,3,-1,1,-3,0,-4,3,-1,0,4,0])]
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
theorem conclusion : AffineWireTree.Solves t2762 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2762

namespace W113Vega13.C08.N2766
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2766
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2766.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x39a8a,0x11012000011,[.raw 2 0x3d77ff5 10 0x13a0201340224020b06]⟩,⟨2,64051,0x1001102111000,[.raw 2 0x1f5f57f 12 0x138020c0203060139020b04]⟩,⟨2,10969,0x1001102110000,[.raw 2 0x1f5f5ff 12 0x138020c040139020b020306]⟩,⟨2,35646,0x1100102111100,[.raw 2 0x17df55f 10 0x1340224020b06013a02]⟩,⟨2,0x1dc9e,0x1102110000,[.raw 2 0x3f5f5ff 12 0x138020139020c020b020308]⟩,⟨2,0x1a8df,0x1102111000,[.raw 2 0x3f5f57f 12 0x1380203040139020c020b06]⟩,⟨2,45318,0x110012000111,[.raw 2 0x35f7fd5 12 0x139020b040138020c020306]⟩,⟨2,0x1f022,0x110012001111,[.raw 2 0x35f7f55 12 0x139020b0203060138020c04]⟩,⟨2,0x30e7c,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,8162,0x1110210001111,[.raw 2 0x15f7f55 12 0x1350224020b020308013802]⟩,⟨2,23562,0x1110010200111,[.raw 2 0x15f7fd5 33 0x492b242a02290dd62314200a1e141a0a160a1205da1002fc0e0ea1170138020304]⟩,⟨2,18014,0x10112000011,[.raw 2 0x3dd7ff5 10 0x13a0224040134020b04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2766.length) := [(1441,0,0),(3583,0,1),(3087,0,2),(3000,0,3),(3251,0,4),(3649,0,5),(2297,0,6),(3037,0,7),(2801,0,8),(2937,0,9),(3043,0,10),(3021,0,11),(3290,0,12),(869,1,1),(2440,1,2),(3049,1,3),(2782,1,4),(2658,1,5),(4056,1,6),(3088,1,7),(4228,1,8),(2630,1,9),(3212,1,10),(3129,1,11),(2081,1,12),(76980,1,24),(1092,2,2),(3023,2,3),(3274,2,4),(3896,2,5),(2828,2,6),(2923,2,7),(3562,2,8),(2728,2,9),(3077,2,10),(3035,2,11),(2902,2,12),(0xff59e,3,3),(3029,3,4),(3148,3,5),(3147,3,6),(3075,3,7),(3107,3,8),(3152,3,9),(3068,3,10),(3109,3,11),(3146,3,12),(0x4390c,3,15),(0x115428,3,16),(0xb18de,3,17),(0x43d37,3,33),(0xbb6df,3,44),(0x98e1a,3,48),(0x15c7be,3,49),(0x3dc340,3,51),(1174,4,4),(2210,4,5),(3824,4,6),(3250,4,7),(3696,4,8),(2668,4,9),(3456,4,10),(3056,4,11),(2403,4,12),(902,5,5),(4524,5,6),(3081,5,7),(3461,5,8),(3269,5,9),(3115,5,10),(2946,5,11),(2340,5,12),(681,6,6),(2978,6,7),(2147,6,8),(3085,6,9),(3058,6,10),(2726,6,11),(4333,6,12),(1703,7,7),(3090,7,8),(3228,7,9),(2961,7,10),(3333,7,11),(3169,7,12),(918,8,8),(3786,8,9),(2680,8,10),(3330,8,11),(4067,8,12),(1303,9,9),(3466,9,10),(2412,9,11),(2821,9,12),(84172,9,43),(1425,10,10),(3433,10,11),(3362,10,12),(1491,11,11),(3447,11,12),(0x32eb5,11,18),(0x2e8f8,11,24),(0x218285,11,29),(0x22d97f,11,53),(0x4fbb02,11,54),(0xc4480,11,56),(1096,12,12),(0xa836b,12,51),(12816,13,43),(60804,16,16),(10429,16,43),(44723,16,50),(27039,18,43),(0x2bfbf,18,48),(91972,18,51),(5267,20,43),(306,22,43),(0xfef08,24,35),(0x53fae,24,36),(0x8229e,24,45),(0x68e8a,24,47),(0x24937,24,51),(0x5b8f8,24,57),(37177,25,29),(2258,26,43),(5684,28,43),(0x1bb1d5,29,35),(0x55818,29,36),(8479,29,43),(0x4d0f0,29,48),(0xd4ced,29,55),(0x45f43,29,57),(35700,31,43),(0x1bd80f,34,36),(17632,34,43),(0x10bdce,34,45),(0x11f216,34,48),(0x1f89c7,34,55),(67274,35,53),(0x6516e,36,47),(0x3f8af5,36,51),(0x15e92f,36,53),(0x8cec7,36,58),(1029,40,43),(5405,40,48),(3256,43,53),(0x1f9ea,46,51),(0x1195fa,47,58),(0x7931d,48,50),(0xf6138,48,53),(0x11c694,48,56),(0x69402,49,58),(0x8259a,50,51),(0x479b1,51,52),(0xbfeb2,51,53),(0x1fea86,51,54),(0x68c7e,51,56),(0x111c8a,53,57),(0xa1914,58,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1875,![9,19,34,0,0,-40,10,5,-14,2,0,4,10]),(859,![7,4,-14,0,-16,-16,-7,24,11,-25,27,-40,3]),(985,![15,-3,3,0,-11,-18,-7,40,24,-13,1,3,-20]),(963,![12,-40,7,0,-20,36,20,-33,35,-3,-22,8,-36]),(78223,![2,0,-3,0,-1,-2,4,0,1,4,-2,0,2]),(1899,![0,2,-1,0,0,-1,-4,3,-1,-2,3,-2,2]),(102,![1,7,22,0,10,-30,2,-2,1,-21,2,40,18]),(2401,![13,25,17,0,-10,-20,-21,40,-14,-6,22,2,-34]),(422,![16,-36,-1,0,-23,-23,40,1,36,-9,3,4,-36]),(218,![10,9,1,0,0,-16,26,-3,-28,40,-11,18,-2])]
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
theorem conclusion : AffineWireTree.Solves t2766 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2766

namespace W113Vega13.C08.N2767
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2767
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2767.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x26020e2cea2417cc0,0x110012001111,[.raw 2 0x35f7f55 12 0x139020b0203060138020c04]⟩,⟨2,0x6e7fbc69d3dec5a0,0x110012000111,[.raw 2 0x35f7fd5 12 0x139020b040138020c020306]⟩,⟨2,0xb10af6647bdfcd60,0x1110012001111,[.raw 2 0x15f7f55 12 0x139020c020b020308013802]⟩,⟨2,0x3e085002b1c3f3260,0x1110210001111,[.raw 2 0x15f7f55 12 0x1350224020b020308013802]⟩,⟨2,0x447d4493c00a69a0,0x1201110000,[.raw 2 0x3f7d5ff 12 0x1380201350224020b020308]⟩,⟨2,0x43aa0b953dec778e0,0x1101210000,[.raw 2 0x3f5ddff 25 0x13802053a012b2823061f061604120e10060e020d0a032815]⟩,⟨2,0xef234867f4872aa0,0x1102111000,[.raw 2 0x3f5f57f 12 0x1380203040139020c020b06]⟩,⟨2,0x3d43576136b3e52e0,0x1101211000,[.raw 2 0x3f5dd7f 33 0x138020304492b242a02290dd62314200a1e141a0a160a1205da1002fc0e0ea117]⟩,⟨2,0x554cf932137c520,0x1110012000111,[.raw 2 0x15f7fd5 12 0x139020c020b060138020304]⟩,⟨2,0x7765eb5f411db69a0,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0x18677db7535463680,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13a02012f02]⟩,⟨2,0x278e299a371e68a0,0x211011000011,[.raw 2 0x3d75ff5 6 0x12f02013a02]⟩,⟨2,0x55f6da241b9b39ec0,0x111021000011,[.raw 2 0x357dff5 30 0x12f02323a0539323705302d2d022b5a24141f281802170210020f019b19]⟩,⟨2,0x11b034f5029842d20,0x1101100111200,[.raw 2 0x175f57f 10 0x13a0135012c06013902]⟩,⟨2,0x1745773a690252fc0,0x1101100110200,[.raw 2 0x175f5ff 14 0x13a01380135020b080139020304]⟩,⟨2,0x3cda37e7ef79bc760,0x1002100111100,[.raw 2 0x1fdf55f 12 0x13a01380135020308012f02]⟩,⟨2,0x267815893cc7dab60,0x110211000011,[.raw 2 0x35f5ff5 14 0x12f022404013a01380135020308]⟩,⟨2,0xd02e3581f8ab79e0,0x1001100110200,[.raw 2 0x1f5f5ff 14 0x13a01380135060139020b020306]⟩,⟨2,0x999dad507ae75400,0x1112010000111,[.raw 2 0x15f7fd5 10 0x135020b040138020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2767.length) := [(0x40a2a560cfbd05ac0,3,38),(0xa6660ade269094a0,3,40),(0x1a0fda1b6f3be3340,3,41),(0x1faf60a20854542a80,11,19),(0x16eece99818b5a6700,11,29),(0x47364618be5c36140,13,48),(0x68e593904c88aa040,16,16),(0xc161d943048f77140,16,39),(0x354ced62b0b1e4bfe,16,43),(0x148fa0121f050b0ac0,16,45),(0x130f79da05b2a52480,16,47),(0x390cb0fc96f49de80,16,50),(0x4035fa90d2abfdbe,18,43),(0x67958211d6297cf20,18,44),(0x184b723b1a18644e0,18,47),(0x2d6a5b8aa52b92420,18,48),(0x73747a0fa079907a0,18,51),(0x1fa94733d4a1eda80,18,56),(0x200f799929bcf492,19,43),(0x2d66840e1c60680e0,19,58),(0x358628e8bdc5cb70,20,43),(0xbf2d3a9aa33523240,20,45),(0x103b0ba6232573fd80,20,51),(0x4d58027eb1fe84b80,22,47),(0x3542f8020154ea3e,23,43),(0x3eb454a418973ac00,23,51),(0xa630c1094814f700,24,24),(0x8045c09d88b56510,24,43),(0x253f9a98cc7df9fba0,24,45),(0x8eeec35948b39d6c0,24,48),(0x75ff9bb3863dfc2a0,24,50),(0x33ab1c603b1bc6280,24,51),(0x3eec2c366298fe6e0,24,57),(0x12db26f15440a2f40,25,29),(0x390cb0fc96f49de80,25,34),(0x72e61b112095b640,25,36),(0xe09231c1a4ea14be0,25,46),(0x86bc3abf109569fe0,25,53),(0xe05a4cf6319724b2,26,43),(0x2b07004665adba1e0,26,53),(0x374e904a27d90984c0,29,35),(0x92c53d2ba590d740,29,43),(0x1851622cbb8b1caa40,29,51),(0xfd8a6e9585a078f20,29,55),(0x1ea4c6e76bc1635f80,29,57),(0x126cb1e49ff36c72a0,29,58),(0x2549868cf54f043140,31,36),(0x574b0b3c13195152,31,43),(0x10d12c6b16620de660,31,47),(0x9daf925e04bed4980,31,51),(0x18829ddeec2c7d9800,34,35),(0x2364089204f86d42e0,34,45),(0x6fc3159a6df5a1e0,34,55),(0x3204597b680ccd0940,36,36),(0xd465ec88dfb0f0e20,36,51),(0x219ec980d199924a,40,43),(0x23878f88e6acbd00,40,51),(0x6386c14b2ccee320,40,56),(0xc4b909f805120360,42,47),(0x142214b56643769b,43,43),(0x21b247b35eb04730,43,44),(0x2d895c1c3173f445b,43,47),(0xb8e6d9b56bb3dabd0,46,48),(0xd1440d65599677470,47,47),(0x4fce44631fd6f7d80,47,53),(0x149feae00a53063c40,48,58),(0xf053d93e0a003b9a0,50,56),(0x5d999b02c06e2ff80,53,55),(0x85f4fab90ff42d90,53,57),(0x216aa29b050cdf66c0,54,58),(0x2fe57faa29d2331220,56,56),(0xb0f7d6f475c7d8570,56,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t2767 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2767

namespace W113Vega13.C08.N2768
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2768
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2768.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x613b3685fc3fd43601c356ae,0x1101210000,[.raw 2 0x3f5ddff 27 0x13802032b642302200c1f021a0c160c122a10140e020d28036917]⟩,⟨2,0x19b190eaa032b9d1bce50734,0x1201110000,[.raw 2 0x3f7d5ff 27 0x138022d392d35052e022b0221241f021802121610020e500c5f17]⟩,⟨2,0x47c647e5c73a15dd5931a0e0,0x1101200111000,[.raw 2 0x177f57f 32 0x1390255383c3741366435053319320f300a2e1e2d022b50243e1f041901a51b]⟩,⟨2,0xf4997e82ac341bd91ac1244,0x2101111000,[.raw 2 0x3fdd57f 10 0x1380203040135020b04]⟩,⟨2,0x9412f63491301896bd120d4,0x102101111000,[.raw 2 0x37dd57f 6 0x12c02013502]⟩,⟨2,0x22a4b5ac7832bf72f7b947ba,0x1000102111100,[.raw 2 0x1fdf55f 8 0x134022404012f02]⟩,⟨2,0x21d9ec1871406b40f36f1e4e,0x1201111000,[.raw 2 0x3f7d57f 12 0x13802030401350224020b06]⟩,⟨2,0x9361b40aaf9d946db36d9c8,0x10211000111,[.raw 2 0x3df5fd5 32 0x55383c3741366435053319320f300a2e1e2d022b50243e1f041901a51b013902]⟩,⟨2,0x10e27e8b4ee7425d6bced50e,0x121011000011,[.raw 2 0x3775ff5 29 0x12f0241392836193532342833553205300f2e1e2d032b04206e0c5a19]⟩,⟨2,0x32f8c75d6b82f0b64bb5781e,0x111012000011,[.raw 2 0x3577ff5 8 0x12f020134022404]⟩,⟨2,0x23b1306c4dbd37ee8d4bc06e,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0x2c309bf663f2fc721ff3a006,0x1110210000111,[.raw 2 0x15f7fd5 12 0x1350224020b060138020304]⟩,⟨2,0x12c6961664226b84c4ef7688,0x1001012110000,[.raw 2 0x1f775ff 8 0x137020136020304]⟩,⟨2,0x1e9d8bb29ba2c71d4acc68ea,0x1020100111100,[.raw 2 0x1fdf55f 29 0x41392836193532342833553205300f2e1e2d032b04206e0c5a19012f02]⟩,⟨2,0x33b806ee6624e209bf8c41d4,0x1121001010011,[.raw 2 0x177ddf5 27 0x5f390a3619345033462e032b46230e210c160212240e7d17013202]⟩,⟨2,0x796375a39f99c2eb9699812,0x10011200111,[.raw 2 0x3df5fd5 27 0x143814361432142d012b2823081f021e08190215080e2d17013902]⟩,⟨2,0x94072d491cb9da41d75588,0x1112010000111,[.raw 2 0x15f7fd5 10 0x135020b040138020304]⟩,⟨2,0x46fa8e82c1e211ad9448b4e,0x1112010001111,[.raw 2 0x15f7f55 10 0x135020b020306013802]⟩,⟨2,0x1ad7f6aeede24b176fb2748,0x110102001111,[.raw 2 0x35dff55 8 0x136020304013702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2768.length) := [(0x8032770f1ef9bc0c8cc8c52,3,38),(0x9b61b4c14c544859798c210,3,40),(0x55628e1b68de7a35e441a18,13,43),(0x3f6d48bb3f24cdeafeceb2d0,13,48),(0x5491932cdef0d98d1ce99dc,14,43),(0x44eb75ec79a03fe03ec63bf2,14,48),(0x8fa1c424e3d6eab1636f3afe,14,51),(0xaa0559759929814b7f514b8,15,48),(0xc49e0e3accb8c1a8b5f16bec,16,16),(0x1d0862b7310971e07cfcb42e,16,43),(0x8736a485c35d3338f93cbb76,16,45),(0x1d0d8d6dfb0dd4f0b510a582,17,48),(0x25ef5952b5e6b265ff70a9d4,17,51),(0x735c757a07bbe2d7433385bc,17,52),(0x2dc5d2b63b2440d275bc5d4,18,43),(0xbc93b2d3bb189d2e18a3c328,18,48),(0x2bcf77cfc934a3c712c06fda,18,51),(0x147af45c80844714d51acb54,18,55),(0x4d0b7fdf48e49b0a46aae0d0,18,57),(0x8286cd896f4a0cd66041d22,19,43),(0x3bd6d762d90ebea7bf0b52d4,19,45),(0x1bb4a28d4c570c0ea15b6e4a0,20,35),(0xd4cba93239318c29d8eada42,20,45),(0x3d22eeeb0660daccffcbb5e,21,43),(0x29ed6a0be7afa8449456cf7a,21,48),(0x1771260dee42b1ef6f8c4bf2,21,51),(0x5bc92796571235e1a927f58,22,43),(0x6dc845bfdb68eb14f635cb10,23,51),(0x4a22667dc8c777b355a90dec,24,25),(0x24b7b402bf203cbd6306cca8,24,36),(0xde21374c31460542edf1da26,24,45),(0x3501825dcc804761a231edbe,24,46),(0x2260f006b60cac436d96138,24,54),(0x24e7b76e2ec343fa08912444,25,31),(0x1a7c3cd8b9653f01c9419e64,25,51),(0x15c1c4947e9c346240328cb00,25,53),(0x5cb1e73ecff61566a5676792,25,57),(0xb4236522e241c185a9e1b62,26,43),(0x658f762ef98df9e451275a,26,48),(0x130e8b8732a5d3db0d04129e,26,53),(0x375ebe8625470acf29317618,26,54),(0x54e2994870e78bc9f94d038,29,35),(0x58db8f04bfde1d1421a428b6,29,45),(0x6a83b9bc1b296203120cd300,29,55),(0x1dbbb71ce92efab7fc0baa44,30,36),(0xb5d69c5e0ec97ba07f77a38,30,43),(0x114653edb303cd0820645f042,30,56),(0x3c2a854969a3eb7f650bd2b4,31,31),(0x4efc983f468cbfbd24cb60,31,39),(0x435c72e981ea57580711b56,31,42),(0xb8388675d47325bc6b171f92,31,50),(0x4f80776a078a803432d9223e,31,51),(0x7a540ea3a274dabd9062348,32,43),(0x67e09451c63fef694804b5ac,33,48),(0xd0d7f810bf58d004b415c19e,33,51),(0x7b609efa8641994235aad068,35,53),(0x79b771b2e537657fc983d35,38,56),(0x1fed2c7ee24a50b5919ed77,40,43),(0x49acae92ef2c85719a7a767,40,48),(0x13c428720292d3d9db7a437,40,56),(0x2414beb61c988088845e94e,41,48),(0x66548554ee5e9a6dd7a408,42,51),(0xaab2127c1afe887d5c588a,43,43),(0x3b062ac274ebc07fcc42427b,45,57),(0x1c41ed674cb958158153e9d9,46,52),(0x196c317820d3a678311f9b365,46,55),(0x20b4bcc06fd068e04f42ebaec,47,47),(0x8cb0c018803429c492792a7a,50,50),(0x8563a8303806415e5f8a3ca8,52,52),(0x18d5600fd6ef98eac5b1f90f0,52,53),(0x1c3dd58377c64fa74fe15d930,52,57),(0xa9a0dba25681d420b44229b3,55,57),(0x1acde666ca87ef6a3e26bec3a,56,56)]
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
theorem conclusion : AffineWireTree.Solves t2768 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2768

namespace W113Vega13.C08.N2771
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2771
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2771.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0xd9bc40aa474d7b748150,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13502012c02]⟩,⟨2,0x2eeedac85354c306f820,0x111012000011,[.raw 2 0x3577ff5 8 0x12f020134022404]⟩,⟨2,0x97a722e46dcd72fa4c60,0x110020001111,[.raw 2 0x35fff55 23 0x13a0223371433052e052c012a1424021d0c1808173c13]⟩,⟨2,0x1234d9d6f78fbd320208,0x102101111000,[.raw 2 0x37dd57f 6 0x12c02013502]⟩,⟨2,0x5a061ef3f45df2950f8,0x1000102111100,[.raw 2 0x1fdf55f 8 0x134022404012f02]⟩,⟨2,0x64171f015e488afc9c58,0x1000120111100,[.raw 2 0x1fdf55f 23 0xf3a1437142d012b4624021f1018081102103c13012f02]⟩,⟨2,0x3aeb51b964258d96f80,0x1010210000111,[.raw 2 0x1df7fd5 8 0x135022404012c02]⟩,⟨2,0xa3e9028c81d3926c9108,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0x5f7c26327e20bd3de3f8,0x110120001110,[.raw 2 0x35dff57 26 0x13902193a64371934042b032a012832230a191e170a0e01c815]⟩,⟨2,0x318eca5e84986032c308,0x1001021110001,[.raw 2 0x1f7d5fd 26 0x193a64371934042b032a012832230a191e170a0e01c815013902]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2771.length) := [(0x10b18774d9aba26a5d7f0,3,18),(0xdffe395b573cb4712940,12,31),(0x15204dfce2cdb8e7fdd88,12,57),(0x585306515c9b015d830,14,52),(0xadcdbeb9a594bb799868,14,54),(0x87ba1d79e0e297eb19f8,14,58),(0x1a33a63f91e3bcc184e0,15,48),(0x720531c86d8b8985950a,16,51),(0x17a5ea610dbd797817460,17,36),(0x9a8b275c33a14ce2a638,17,48),(0x1778b4fee18b5a5d8df0,18,18),(0xa64a4cdb4e8f5ffa3970,18,36),(0x5b824d90da7e300cab08,18,44),(0x4a41b7c88b4d96e49b18,18,58),(0x66f8625d679dc12b670,19,35),(0x7c09509b8503b56eaa0,20,43),(0x43e3b9316ca9241697b0,20,45),(0x18ba9c77ca8dcc57c0360,20,50),(0x2c0a036388225419651a8,20,55),(0x489b1fe6b948f8d02c0,21,43),(0x605130d8be4ad7964d12,21,51),(0x1366384d0164849ad88,22,43),(0x2a19fe363e9631dc3768,23,46),(0x66351c19deb498532e68,23,55),(0x1cba01379ad4ceed47550,24,36),(0x1a4c92611120055bd020,24,45),(0x5e2ef0885ec84aa0e098,24,48),(0x63e5bee554a07fd178f8,24,50),(0x92c9782393f45790f628,24,51),(0x136b53a55d0ab92627b78,24,52),(0x1ed24065639f3890ee810,25,34),(0x5e802aecf2715314c00,25,42),(0x11a28cdc0593894bde78,25,43),(0x96856c9bf081e9397f58,26,51),(0x128115b2cc0556d082510,27,46),(0x1c346319daf9b6a1fda8,27,55),(0x3f12164b44d7df99dd70,29,35),(0x22239ad566b3df2bc578,29,45),(0xcfb33f10e68ffbae74d8,29,46),(0x345003d8f6f6ec9999a0,29,55),(0x747cfb0a914ecace4158,30,51),(0x10b544f0126a891097700,31,51),(0x7af0ed4a96587b39b4e0,31,55),(0xf769cc7e9cb89510e0b8,32,51),(0x217f8cee237b9a1a454b0,34,45),(0x3b1a711f1a55355318d48,34,48),(0x4fa014859c2be2d222f90,34,58),(0x5ea32a9e274a38e3c78,36,40),(0x314221e14e572051b828,37,58),(0x2380f0f9394fc38b4b4,38,43),(0x1bb91a1c6f12c2948884,38,48),(0xeba850891f5468ac108,38,54),(0x3122254e179a4f5ae048,38,58),(0x12209cf9e61cbd64f30,39,43),(0xeca25eac0d4aa78a1c,40,43),(0xdcebf277f4c9da3e018,40,58),(0x104d95a10702c67f23c,41,43),(0x779ab3fb34b20a91e8,42,47),(0x2e10da05718361a632b7,42,51),(0x183c2020196c5761edc,43,43),(0x663ed9af38a52e28ea8,43,45),(0x3c54cd75593fe9e7eacc,43,46),(0xa5c2c4f6c2c6e078738,43,50),(0x30af5d5e7f4be26b3944,43,51),(0x332f92d58c22426329170,44,46),(0x1a7767d4f2ada704e2e3b,45,51),(0x935e014f8021987b08398,45,53),(0x1d406c0d98310d7634ca0,46,50),(0x11697db677a5c25cb7df0,46,52),(0x5cd4e67a6cc80d78018cc,46,55),(0x8834837e012f122c0758,48,48),(0x3c1d90f455cdec2d5195c,48,51),(0x1da8d9e38663b75710e4c,48,53),(0x26e6028e7c45f463919bc,50,50),(0x16db025a0d3feb6a74914,50,51),(0x3deb86e8d83c144144e0,50,53),(0x25950eee4fec4ee486188,52,53),(0x8264152ee0765906289c,52,54),(0x61b725224558b6b385738,52,55),(0x30493240c2f4f223bfaf4,53,53),(0x408d9882f1f3f2ffdc138,53,54),(0x1e1f077ef8d224e1cedd0,53,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t2771 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2771

namespace W113Vega13.C08.N2772
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2772
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2772.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x7782ac801bdea5593ca8,0x102101111000,[.raw 2 0x37dd57f 6 0x12c02013502]⟩,⟨2,0x14594ddc7c6525f7a1f40,0x2110010001111,[.raw 2 0x35f7f55 6 0x13802013a02]⟩,⟨2,0x4cc6a5981b5b432ca78a0,0x110210001111,[.raw 2 0x35f7f55 23 0x29339082b032a281f0a1b281628120a1002ac11013a02]⟩,⟨2,0x31a1b741b034476c10cc0,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13502012c02]⟩,⟨2,0xf50f5acdffdc9743a408,0x1001201110000,[.raw 2 0x1f7d5ff 23 0x13a02029339082b032a281f0a1b281628120a1002ac11]⟩,⟨2,0x3ea007a5a12e4c8149c40,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0x20401b8b7cfe34ff1f688,0x1000102111100,[.raw 2 0x1fdf55f 8 0x134022404012f02]⟩,⟨2,0xf79167a7787fa7ea40d8,0x1010210000111,[.raw 2 0x1df7fd5 8 0x135022404012c02]⟩,⟨2,0x2cc2e642eea81abb3f810,0x1000120111100,[.raw 2 0x1fdf55f 27 0xf3919381e3714340a310a30012b78241e23021f1a185f17012f02]⟩,⟨2,0x1566cc78748fed17abf8,0x111021000011,[.raw 2 0x357dff5 27 0x12f020f3919381e3714340a310a30012b78241e23021f1a185f17]⟩,⟨2,0x4235841204bc80bac0d0,0x110120001110,[.raw 2 0x35dff57 31 0x1390204d8371934192b0d2a022804a6230a1e0a1a0a1901e617780e09c917]⟩,⟨2,0x27cad8c283af75e10a9e8,0x1001021110001,[.raw 2 0x1f7d5fd 31 0x4d8371934192b0d2a022804a6230a1e0a1a0a1901e617780e09c917013902]⟩,⟨2,0x3e7420c30eec11bdb300,0x1001001110201,[.raw 2 0x1f7d5fd 11 0x1934012b012a1907013902]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2772.length) := [(0x21efc38f63ab0e21c4660,3,38),(0x6d0138922d6a9f6d1f80,3,40),(0xb33a50802e06bf0e3a870,11,18),(0x62c5d81e342eee5eab30,13,35),(0x714b1b3070d21ecc8046,13,43),(0x50c689f66fa801e98a0a8,14,48),(0x61751386320c990f8b4f0,14,53),(0x40c54db9ea2b1c85b2128,14,54),(0x3d72d9a59d07858dce180,15,48),(0x596bb1a1de50f970df7d0,16,34),(0x134d45e26540cd91effa0,16,35),(0x99984aed3aa3e8a564c4,16,43),(0x68de3d9b93e77cdc3efb8,16,48),(0x13ae63fcdf95a9d79d1c0,16,51),(0x94dc7c277921fa71a87e,20,43),(0x6ec3ddf0237103f579228,20,45),(0xf9312f5b94ea5bbc1c78,20,51),(0x3fca89c066e371e389668,20,57),(0x348f3726d538e12cdfb00,21,53),(0x4b28269e38d4e8a932b18,21,57),(0x14f0f467711ae0452e67c0,22,35),(0xa2d6faf2049e432be9e,22,43),(0x74c211572e617e505d978,22,51),(0x2bae8d45837b1f8f4d5a8,22,55),(0x9cd80020ba261b14e3fd0,22,57),(0xd33bcfe01a2be0dfed740,24,45),(0x1e5bc7d7c8597a137f698,24,46),(0x3965900db33da390e4500,24,48),(0x5f19e91628c88b41682c8,24,50),(0x2cd79127a9056f53467c0,24,52),(0x6cd693211731bfdb817f0,24,58),(0x7ec23eda185ba7880c7a,25,43),(0x24b6c4e3eaa2549bd9d68,25,53),(0x2779935e8b4e2ed1a546,26,43),(0x10bebe01d18ce8b3a2b0,26,45),(0x39dd36719e03984f92228,27,46),(0x123fae7d6a866e0e7d358,28,57),(0x2f3ed79e96c8f0c81b1f0,29,35),(0x7788484f83e13404605e,29,43),(0x5d161abe8c76f588ad48,29,45),(0x1bd7c313d3d5fd27315b8,29,50),(0x9d811a8a5e35eb381dff8,30,57),(0xb4056d88356fb080ca28,31,43),(0x422656b06d4af23e2fb40,31,47),(0x280f6101e9095abcded20,31,55),(0x8f6f99d230e8b4399e8c8,31,57),(0x69ff5b36bcf7557a33b60,32,51),(0x2eec3e154263fb081dc2,33,43),(0x69ff5b36bcf7557a33b60,33,55),(0x8913dbe1c29202def6c8,33,57),(0x16d2cbe430a033b4e2a70,35,41),(0x1e640acb8f233df53f280,35,56),(0xebb9f8e47d7a12e11c10,36,44),(0x3a185d0092b1f9b2fe60,38,52),(0xf6fd7c1274569bf4c44,40,43),(0xe82f0c27a2f53a4b640,40,44),(0x81eccce3f624f9c1aa50,41,57),(0xe3611e0cdd523679239c,42,51),(0x2e881918f1a72886c4b0,42,57),(0x7185dfdd6c5fc77948e,43,43),(0x9e8a7f8b3d7b7cb9cd91,43,45),(0x361b05571139ecc3a935,43,46),(0xbe2ae1c5fb502dddbe7fc,44,46),(0xd097aa0e6355d0d7feec,44,50),(0x2548fea5f1e8f1113a7a10,45,53),(0x1a15f354ff41542364d004,46,47),(0xf9da66390bb74d73578bc,46,50),(0x29bc983d766405d286830,46,52),(0xe2ba46972179f23db4500,46,55),(0x1804a6cf61beb92ac8884,47,47),(0xf5cc21ef621474c359de4,48,51),(0x57534ca1dee696926d9c,48,55),(0x999f201e0892cde2833c0,50,50),(0x4592d6f32b4617a026fcc,52,52),(0x165f70499b6da9dcb9974,52,55),(0x1855833acd3a3296acd9c8,52,58),(0x43663b6696915d1eb83a0,53,53),(0x18fc4af2bc358b1eb138,53,54),(0xb2a4d44cfe57796485fdc,56,56)]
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
theorem conclusion : AffineWireTree.Solves t2772 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2772

namespace W113Vega13.C08.N2775
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2775
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2775.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 22 → CachedRows.Data := ![⟨2,0xa97ea4e844d2bededa5c7c,0x11012000011,[.raw 2 0x3d77ff5 10 0x13b0201340224020b06]⟩,⟨2,0x14d2888fbe54973d46017c,0x102101111000,[.raw 2 0x37dd57f 6 0x12c02013502]⟩,⟨2,0x810feaac7e52d03d5542e8,0x1100102111100,[.raw 2 0x17df55f 10 0x1340224020b06013b02]⟩,⟨2,0x1b68643e1f6dc3fec72494,0x11011000021,[.raw 2 0x3d75ffd 8 0x13b020130020b04]⟩,⟨2,0x73e2dcd6bf695ee11bee8c,0x1121001010011,[.raw 2 0x177ddf5 12 0x13901380133020908013202]⟩,⟨2,0x24400d75af1a53cbd78af0,0x1110010001112,[.raw 2 0x15f7f57 10 0x13802013a0139013206]⟩,⟨2,0x182314c585231cba0c9c40,0x1120010001111,[.raw 2 0x17f7f55 12 0x13802013901330132020908]⟩,⟨2,0x15d976f4730d4a4b031680,0x1101110002,[.raw 2 0x3f5d5ff 10 0x13a0139013206013802]⟩,⟨2,0x34969ce567f7eb295936e0,0x101201111000,[.raw 2 0x377d57f 8 0x12c020135022404]⟩,⟨2,0x127093dc4e964d213015d8,0x10110201100,[.raw 2 0x3dd7f5f 10 0x132020139020b020106]⟩,⟨2,0x1bf36d4f4315caeed33a8c,0x1110020001111,[.raw 2 0x15fff55 10 0x13802013a0137013206]⟩,⟨2,0x26d78fec0aadd89ac24a98,0x1101021010011,[.raw 2 0x177ddf5 10 0x13a0138013706013202]⟩,⟨2,0x421202d84d816b292900e4,0x101101010021,[.raw 2 0x375ddfd 6 0x13a02012d02]⟩,⟨2,0x177ab41f50902745b10c80,0x10110201110,[.raw 2 0x3dd7f57 8 0x127020139020b04]⟩,⟨2,0xdba3de655de2bbc7549e8,0x110110001112,[.raw 2 0x35d7f57 10 0x13a0138013206013902]⟩,⟨2,0x1eb8d31625ab2812c65e0,0x110110201110,[.raw 2 0x35d7f57 8 0x127020b04013902]⟩,⟨2,0x1109469dfe5507acf6ff1c,0x1001001210011,[.raw 2 0x1f7ddf5 8 0x139020104013102]⟩,⟨2,0x2131cf8980417734f4dd78,0x1101001210011,[.raw 2 0x177ddf5 10 0x139020b020106013202]⟩,⟨2,0x599a9e2af52c3c63a19ea0,0x1010210000111,[.raw 2 0x1df7fd5 8 0x135022404012c02]⟩,⟨2,0x377dca4509abae6954fb28,0x1001001210001,[.raw 2 0x1f7ddfd 8 0x139020127020b04]⟩,⟨2,0x1c88da242da89214f49c58,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13502012c02]⟩,⟨2,0x18b0f1504f8ea3eae31c60,0x1121110000,[.raw 2 0x3f5d5ff 10 0x13a0137013206013802]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2775.length) := [(0x2913026dddc0582d00c6dfc,3,55),(0x56aee41bcbfe883d4f61a00,11,52),(0x5d9923956e6ac1a213b540,12,26),(0x35ba58abef79642a16bea80,12,48),(0x19e195e9313824e8f6e118,13,43),(0x13d328653446e2947074e10,13,58),(0x743ffcfd5495428d0f4610,14,48),(0x529e0a12ad31e443308270,14,53),(0x11c6fb137124ca7bdeb975c,14,56),(0x1d1eb9325ad42ad5cf5b10,16,35),(0x3ed695b4c219d2463ba3e,16,43),(0x1892199d8fb4434f726f5b8,16,48),(0x3376d115dfd99f0559472,17,43),(0x4893aebac2ff70bf119a94,17,48),(0x23242150ad0cf61061e23e4,17,52),(0x14a7b7610cf8685635fe934,17,58),(0x112fe62e3fd4a828990d10,18,35),(0xfb21798b0cd820b6b211e,18,43),(0x1667ded6c3cd8d6d4cad118,18,48),(0xae7f8cfa3b363ce558f70c,18,55),(0x1f2374447c433cf7ee7958,19,48),(0x6cc2b465b8e662c5f8500,20,43),(0x27a2b63adeb2a0e4fba28,21,43),(0x1fd55c6f7a8f5093814ad0,22,36),(0x70068169ae43f642c0d0,24,35),(0x635ff69373b247d5cd5c36,24,45),(0x28e7bae261753616e958f6,24,52),(0x23142eced42932f6314aec,24,55),(0x30883143d818d87b520aa4,24,56),(0xc0fc1f2cb9d457a019faca,24,59),(0x26e52a29e7fb0900c223488,25,53),(0x6d8731023a9e549c5fba30,27,51),(0xec2a3fac9021be335765d8,29,31),(0xbe5f6abe4301c9b4a2e20c,29,55),(0x83780a5a52cc46332b42f8,29,58),(0x163d1baccdbf4722ae25c18,30,34),(0xb7ee3b887d82c53d7c4314,30,51),(0x6bd3a9557bcc57ffadaa4c,31,53),(0x6bec2a3356deb609fcaf8,32,43),(0x5a5757fe102030b527f704,32,51),(0x22698606283631b87c046,33,43),(0x177b6992ab5035a228f9c88,34,36),(0x79f4294bea10984ac6e10,35,40),(0xb4dc11ed2d7ff7cf3a76cc,35,51),(0x1e0a54d55858057317e8f,40,43),(0x1a1f37e19b9a7bb42b436,40,59),(0x14d74d62da42e98c7db59,41,43),(0xfaaea47090d91020445bc,42,48),(0x16e2887d0ac9ec90a3147a,42,59),(0x386238582289247be9694,43,46),(0x10b1fe49ad716d355caeb5,43,48),(0x894fc63940b1340fd689f,43,52),(0xf8097ebee812cac4ab5e7c,44,44),(0x440d32fdd0cf787bd27ba,44,51),(0xcba526b97dc333aa3bfb62,46,55),(0xbaa12e625701a336280a86,46,59),(0x201f64f1303926035a66170,47,59),(0x3f6c9ac60a26b5e56859c9a,48,53),(0x359b0cbf094eb65b848b4e0,48,57),(0x2323d2a456b82e14b685244,50,50),(0x14f04be0dc741724ca60882,51,52),(0x1740f61cb322885252418bc,52,56),(0x236bb0ab58fd79c8c240416,53,55),(0xa261b9db6cccff17381046,54,54),(0x14d50f6287d04f9d9e14eee,55,58),(0x40d7073facd8ad8fc95db52,55,59),(0x3cac62d6d2a6783d210baaa,56,56),(0xffa8e2ef9fe398675c7a20,57,57),(0x1028aeb43bba9460559e580,57,58),(0xda4c003ee284fc6fa0d4a6,58,58)]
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
theorem conclusion : AffineWireTree.Solves t2775 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2775

namespace W113Vega13.C08.N2776
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2776
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2776.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,36041,0x102101111000,[.raw 2 0x37dd57f 6 0x12c02013502]⟩,⟨2,67663,0x211011000011,[.raw 2 0x3d75ff5 6 0x12f02013b02]⟩,⟨2,0x39a29,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13b02012f02]⟩,⟨2,6127,0x1101110002,[.raw 2 0x3f5d5ff 10 0x13a0139013206013802]⟩,⟨2,15701,0x1110020001111,[.raw 2 0x15fff55 10 0x13802013a0137013206]⟩,⟨2,17619,0x1121001010011,[.raw 2 0x177ddf5 12 0x13901380133020908013202]⟩,⟨2,51649,0x1000120111100,[.raw 2 0x1fdf55f 34 0x3f43b048d37323003f42d152b012a07b62401dc1f039a180a17140f0ca717012f02]⟩,⟨2,45815,0x1101021010011,[.raw 2 0x177ddf5 10 0x13a0138013706013202]⟩,⟨2,0x190f9,0x101101010021,[.raw 2 0x375ddfd 6 0x13a02012d02]⟩,⟨2,87234,0x1101201010011,[.raw 2 0x177ddf5 8 0x13a020c04013202]⟩,⟨2,28680,0x110110201110,[.raw 2 0x35d7f57 8 0x127020b04013902]⟩,⟨2,50268,0x110110001112,[.raw 2 0x35d7f57 10 0x13a0138013206013902]⟩,⟨2,0x18958,0x1001001210001,[.raw 2 0x1f7ddfd 8 0x139020127020b04]⟩,⟨2,0x1a603,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13502012c02]⟩,⟨2,45749,0x1010210000111,[.raw 2 0x1df7fd5 8 0x135022404012c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2776.length) := [(3950,0,0),(8579,0,1),(8334,0,2),(7626,0,3),(7501,0,4),(7692,0,5),(8014,0,6),(7588,0,7),(7143,0,8),(8366,0,9),(7395,0,10),(7434,0,11),(8374,0,12),(3699,1,1),(7557,1,2),(7695,1,3),(8252,1,4),(7771,1,5),(7915,1,6),(7677,1,7),(7592,1,8),(8425,1,9),(7326,1,10),(7359,1,11),(7981,1,12),(3805,2,2),(7720,2,3),(8275,2,4),(7946,2,5),(7878,2,6),(7482,2,7),(7343,2,8),(7712,2,9),(7595,2,10),(7756,2,11),(8108,2,12),(3943,3,3),(7619,3,4),(7928,3,5),(7896,3,6),(7890,3,7),(7899,3,8),(7890,3,9),(7891,3,10),(0x362c46,3,11),(7882,3,12),(0x3a4e0,3,31),(52128,3,32),(1866,3,40),(0x285e02,3,44),(0x24ce53,3,47),(0x27a7d3,3,49),(0xc7cb5,3,52),(0xb35df,3,55),(78904,3,56),(47697,3,57),(3844,4,4),(7555,4,5),(7559,4,6),(7829,4,7),(7886,4,8),(7597,4,9),(7806,4,10),(7681,4,11),(7365,4,12),(3897,5,5),(7694,5,6),(7870,5,7),(7967,5,8),(7180,5,9),(8191,5,10),(8298,5,11),(7664,5,12),(3976,6,6),(7796,6,7),(7697,6,8),(7878,6,9),(7827,6,10),(8192,6,11),(8074,6,12),(4044,7,7),(8089,7,8),(8142,7,9),(7829,7,10),(7506,7,11),(7844,7,12),(4157,8,8),(7549,8,9),(8168,8,10),(7865,8,11),(7395,8,12),(39134,8,43),(4311,9,9),(7733,9,10),(7510,9,11),(8542,9,12),(3926,10,10),(7949,10,11),(7571,10,12),(4121,11,11),(7588,11,12),(0x1f67b,11,48),(4239,12,12),(25937,13,43),(5944,16,43),(78202,17,58),(35684,18,43),(0x50c89,18,48),(0x2ffbd,18,51),(67912,18,52),(852,20,43),(30644,22,51),(1201,23,43),(0x29d7f,24,57),(81580,25,53),(75625,25,59),(0x69133,26,46),(0x29688,27,51),(2757,29,43),(0x2ea08,29,48),(0x22db2,29,55),(18267,29,58),(299,31,43),(0x2c91c,31,51),(0x65d72,31,53),(0x101253,34,48),(0x2ced4,34,52),(0x6ddea,34,55),(0x7fdb9,35,46),(0x19ddbc,36,44),(0x7215f,36,52),(1551,40,43),(30701,43,46),(4532,43,47),(10706,43,56),(3382,43,58),(0x6e5c4,44,55),(56111,44,57),(0x1d275,44,58),(0xd3186,45,53),(0xa497b,45,59),(0xfe4c8,46,52),(0x78bb3,47,51),(0x8cc50,47,53),(0xdfd68,47,58),(17169,48,54),(0x5049b,48,56),(0x48b26,48,57),(0x140e19,48,59),(0x53501,50,51),(0x2df6c,51,53),(24825,51,54),(99730,51,57),(0x44262,51,58),(0x3f4fc,52,57),(0x6e49e,52,58),(55380,54,58),(86158,57,58),(0x23e91,58,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(710,![21,-3,29,0,-15,9,9,-27,-25,-24,-6,40,19]),(2180,![21,20,3,0,-9,-12,10,4,-23,40,-14,-19,34]),(953,![5,40,-4,0,-1,-28,-8,11,-7,-26,28,2,3]),(1321,![9,8,-25,0,0,-27,36,-8,15,23,-4,40,-23]),(0x2b0a7,![0,1,-1,0,1,0,0,-1,-2,0,-1,2,4]),(342,![4,-15,13,0,-11,-5,2,6,20,4,10,-20,-40]),(189,![21,4,26,0,-16,-15,-15,-1,5,-29,5,40,-4])]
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
theorem conclusion : AffineWireTree.Solves t2776 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2776

namespace W113Vega13.C08.N2778
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2778
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2778.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x19f6a,0x110102000111,[.raw 2 0x35dffd5 8 0x136020137020304]⟩,⟨2,66321,0x111021000011,[.raw 2 0x357dff5 25 0x12f020f3a14370f30012b1e24081f0e1802110410140b3715]⟩,⟨2,20711,0x102101111000,[.raw 2 0x37dd57f 6 0x12c02013502]⟩,⟨2,0x3fc52,0x1000120111100,[.raw 2 0x1fdf55f 25 0xf3a14370f30012b1e24081f0e1802110410140b3715012f02]⟩,⟨2,57326,0x1101001210001,[.raw 2 0x177ddfd 8 0x139020b04012702]⟩,⟨2,45206,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,27498,0x1120010001111,[.raw 2 0x17f7f55 12 0x13802013901330132020908]⟩,⟨2,85339,0x1001001210001,[.raw 2 0x1f7ddfd 8 0x139020127020b04]⟩,⟨2,28573,0x1101001210011,[.raw 2 0x177ddf5 23 0xa3b053605330a23041902130211020e0a011413013202]⟩,⟨2,1227,0x121101010011,[.raw 2 0x375ddf5 23 0x1290a21201d051c051b051a05140511050d6913013a02]⟩,⟨2,68503,0x1121001010011,[.raw 2 0x177ddf5 31 0x233b143a0a390a341e3314300f2e0421101d02160212100e0a0d501b013202]⟩,⟨2,44058,0x120101010011,[.raw 2 0x37dddf5 29 0x3236019633322e062b01290a21141f141c14131410029315013a020904]⟩,⟨2,0x1f76c,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13502012c02]⟩,⟨2,46111,0x110110201110,[.raw 2 0x35d7f57 8 0x127020b04013902]⟩,⟨2,12701,0x1010210000111,[.raw 2 0x1df7fd5 8 0x135022404012c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2778.length) := [(3214,0,0),(5951,0,1),(5708,0,2),(6236,0,3),(6963,0,4),(6638,0,5),(5889,0,6),(7012,0,7),(6436,0,8),(5821,0,9),(6156,0,10),(5739,0,11),(5821,0,12),(3017,1,1),(5601,1,2),(6439,1,3),(6482,1,4),(6869,1,5),(6610,1,6),(7415,1,7),(7025,1,8),(6176,1,9),(6253,1,10),(5222,1,11),(5688,1,12),(0x1c8cea,1,58),(2617,2,2),(6675,2,3),(6731,2,4),(6516,2,5),(5757,2,6),(7968,2,7),(6973,2,8),(5678,2,9),(6802,2,10),(5447,2,11),(5921,2,12),(3258,3,3),(6058,3,4),(6459,3,5),(6648,3,6),(6006,3,7),(6446,3,8),(6683,3,9),(6388,3,10),(6830,3,11),(6564,3,12),(90159,3,17),(0x2ffc2,3,24),(0x24152a,3,36),(0x224cb,3,37),(0x109de8,3,44),(0x10e7b4,3,49),(0x5b123,3,50),(0xa8cc5,3,55),(0x5fc78,3,58),(0x280970,3,59),(3450,4,4),(6047,4,5),(6386,4,6),(5719,4,7),(5896,4,8),(6595,4,9),(6007,4,10),(6394,4,11),(6434,4,12),(3307,5,5),(6565,5,6),(5816,5,7),(6057,5,8),(6524,5,9),(6254,5,10),(7327,5,11),(6833,5,12),(3656,6,6),(6725,6,7),(6653,6,8),(7060,6,9),(6041,6,10),(5758,6,11),(6562,6,12),(2844,7,7),(6013,7,8),(6454,7,9),(6668,7,10),(6445,7,11),(6415,7,12),(3063,8,8),(6675,8,9),(6646,8,10),(6769,8,11),(6858,8,12),(3594,9,9),(6075,9,10),(6194,9,11),(6759,9,12),(0xba866,9,48),(3396,10,10),(6469,10,11),(6259,10,12),(3743,11,11),(6440,11,12),(3140,12,12),(0x28ce6,12,43),(15279,18,43),(92999,20,58),(3564,22,43),(3330,23,43),(0x9e023,24,36),(0xde125,24,48),(0x25de7,24,57),(0x2a43c,24,58),(24592,24,59),(2458,25,43),(0x28747,25,51),(0x3def7,25,59),(0x6d106,26,46),(0x3c8c1,26,51),(3361,29,43),(88743,29,52),(14297,30,51),(28321,31,51),(0x7885f,31,59),(3047,33,43),(0x2dba8,33,51),(0x6aefd,34,48),(32115,35,46),(0x845de,35,51),(14981,36,43),(0x33467e,36,51),(0x18aacb,36,52),(0x7d7ac,36,55),(0x187697,36,58),(0x407fa,36,59),(0x2b2a3,39,58),(1528,40,43),(487,43,43),(6594,43,46),(13852,43,48),(4847,43,57),(0x879ff,44,51),(0x24b63,44,57),(59579,45,51),(0x115fed,46,47),(0xed25b,46,52),(35796,46,56),(91727,47,48),(0x966ba,47,58),(0x65a76,48,49),(0x8c1bb,48,50),(0x103a5f,48,51),(0x10473b,48,53),(0xfbeb0,48,59),(0x84c30,51,56),(0x4311c,51,59),(0x147406,53,58),(0x161207,55,59),(89438,56,59),(0x888e6,59,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(121,![20,19,40,-11,-14,-5,4,-33,-15,3,5,14,-1]),(38,![14,40,-24,0,-4,8,13,12,-18,-8,-15,7,22]),(162,![9,22,17,18,-8,-28,9,25,1,-20,19,-40,-19]),(622,![28,40,4,-5,-22,24,-3,-7,-24,-26,-4,26,-2]),(389,![13,5,26,-14,-2,-8,37,-26,13,29,-40,13,5]),(2369,![23,40,17,0,-8,-18,3,-17,-26,0,1,23,27]),(1960,![1,-11,21,-3,-10,-5,-40,6,-2,-31,30,13,-10]),(397,![4,22,16,-12,-7,-14,9,20,0,-6,6,-40,-12])]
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
theorem conclusion : AffineWireTree.Solves t2778 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2778

namespace W113Vega13.C08.N2779
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2779
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2779.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,51402,0x111021000011,[.raw 2 0x357dff5 25 0x12f020f3a14370f30012b1e24081f0e1802110410140b3715]⟩,⟨2,29097,0x111012000011,[.raw 2 0x3577ff5 8 0x12f020134022404]⟩,⟨2,13144,0x101101211000,[.raw 2 0x375dd7f 11 0x12c02192d012b012a1907]⟩,⟨2,0x239bf,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13502012c02]⟩,⟨2,35360,0x1010010200111,[.raw 2 0x1df7fd5 11 0x192d012b012a1907012c02]⟩,⟨2,0x2ce32,0x1000120111100,[.raw 2 0x1fdf55f 25 0xf3a14370f30012b1e24081f0e1802110410140b3715012f02]⟩,⟨2,64465,0x1120010001111,[.raw 2 0x17f7f55 19 0x138020a3b0f3a0a390a2c0a22081d02180f0f]⟩,⟨2,37526,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,36224,0x1000102111100,[.raw 2 0x1fdf55f 8 0x134022404012f02]⟩,⟨2,32899,0x1121001010011,[.raw 2 0x177ddf5 12 0x13901380133020908013202]⟩,⟨2,0x1bb06,0x110112001110,[.raw 2 0x35d7f57 10 0x13b0138012c06013902]⟩,⟨2,1835,0x1101001210011,[.raw 2 0x177ddf5 10 0x139020b020106013202]⟩,⟨2,0x1f049,0x121101010011,[.raw 2 0x375ddf5 23 0x1290a21201d051c051b051a05140511050d6913013a02]⟩,⟨2,78911,0x1001001210001,[.raw 2 0x1f7ddfd 8 0x139020127020b04]⟩,⟨2,25638,0x1001002111001,[.raw 2 0x1f7f57d 10 0x139020304013b020b04]⟩,⟨2,23323,0x120101010011,[.raw 2 0x37dddf5 29 0x3236019633322e062b01290a21141f141c14131410029315013a020904]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2779.length) := [(6432,0,0),(12198,0,1),(12089,0,2),(11006,0,3),(11603,0,4),(10646,0,5),(11165,0,6),(11033,0,7),(10195,0,8),(10977,0,9),(11220,0,10),(10852,0,11),(11815,0,12),(6690,1,1),(10411,1,2),(10858,1,3),(11271,1,4),(12002,1,5),(11583,1,6),(11163,1,7),(9613,1,8),(11965,1,9),(11332,1,10),(11036,1,11),(13081,1,12),(0x32c8f,1,53),(0x1290a2,1,57),(6722,2,2),(11375,2,3),(11276,2,4),(9510,2,5),(11586,2,6),(11076,2,7),(12237,2,8),(10442,2,9),(11591,2,10),(11825,2,11),(11408,2,12),(5812,3,3),(10717,3,4),(11601,3,5),(10687,3,6),(12667,3,7),(11235,3,8),(11680,3,9),(12156,3,10),(0x1225ba,3,11),(10923,3,12),(0x54e76,3,17),(0x169eb4,3,24),(98634,3,35),(0x17c4eb,3,36),(1973,3,42),(29178,3,44),(0xb10ed,3,49),(0xc4d68,3,55),(0x125bb2,3,59),(6327,4,4),(11253,4,5),(10984,4,6),(10996,4,7),(11368,4,8),(11270,4,9),(10717,4,10),(10773,4,11),(10820,4,12),(6660,5,5),(10977,5,6),(11834,5,7),(10998,5,8),(11843,5,9),(11538,5,10),(11334,5,11),(11088,5,12),(6729,6,6),(10204,6,7),(11558,6,8),(12280,6,9),(10695,6,10),(11791,6,11),(12978,6,12),(6328,7,7),(11421,7,8),(11146,7,9),(12239,7,10),(11597,7,11),(10276,7,12),(6697,8,8),(11064,8,9),(11393,8,10),(11667,8,11),(10439,8,12),(6164,9,9),(11091,9,10),(11813,9,11),(12100,9,12),(6067,10,10),(11566,10,11),(10897,10,12),(5376,11,11),(11899,11,12),(0x2eb80a,11,48),(0x9a1af,11,51),(6876,12,12),(36962,12,43),(7546,12,48),(0x43cae,17,48),(19076,18,43),(10101,19,43),(17306,20,43),(18848,24,43),(0x814c1,24,48),(85123,24,51),(51700,24,58),(0x3bf4c,24,59),(0x266ae,25,53),(0x830cb,29,35),(6192,29,43),(0x3f7d7,29,48),(46157,29,55),(55457,29,58),(0xab38e,31,51),(0x26272,31,58),(7749,34,43),(0x5ba5a,34,48),(0x4096c,34,51),(0x21d5f1,34,58),(0xdd37b,34,59),(0x70336,35,46),(5152,35,51),(39316,36,43),(0x1a29a9,36,44),(0x1e0cb,36,51),(0xa9991,36,52),(0x2c371,36,56),(0x283fb5,36,58),(2126,40,43),(1245,43,43),(22676,43,46),(71738,43,51),(14630,43,57),(57150,44,51),(68492,45,53),(0xbd24f,46,52),(47567,46,56),(0x7780b,47,47),(0x726fe,47,52),(0x6cf86,48,51),(0x2ea26,48,53),(0x2a94d,48,57),(0xb4c7d,48,58),(0xc91c1,50,59),(0x34244,51,54),(0x4ead5,51,59),(0x12cb74,53,59),(38466,54,56),(0x45604,56,56),(0x3b01b,56,57),(0x56c61,56,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(329,![25,40,-31,-6,-15,36,24,-28,-35,0,-8,11,31]),(1372,![26,-8,-3,40,-17,-15,4,20,-26,11,13,6,-10]),(692,![1,40,-35,-2,6,19,0,3,-35,24,-5,-8,24]),(427,![12,9,26,-17,-3,-32,38,-29,-2,8,-15,7,40]),(1882,![34,35,40,11,-27,-22,-38,24,-32,-31,32,-5,12]),(111,![11,11,-10,35,2,1,8,-14,-1,-11,-4,40,-8])]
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
theorem conclusion : AffineWireTree.Solves t2779 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2779

namespace W113Vega13.C08.N2782
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2782
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2782.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,91211,0x100102111000,[.raw 2 0x37df57f 25 0x13502193419321930372e012b02210a1b02180215160e5515]⟩,⟨2,0x24c5a,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13702012f02]⟩,⟨2,0x311ff,0x1000120111100,[.raw 2 0x1fdf55f 28 0x19377d3501962d062b012602ac240a1f0a197818320e02c515012f02]⟩,⟨2,21525,0x1101001210011,[.raw 2 0x177ddf5 31 0x19b36019b35062b02de230421041a4a13021202117e0e060d02de17013202]⟩,⟨2,79223,0x211011000011,[.raw 2 0x3d75ff5 6 0x12f02013702]⟩,⟨2,13540,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12e02013702]⟩,⟨2,0x3a4a4,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,25581,0x1011010200111,[.raw 2 0x1d77fd5 27 0x1933082b022a012602de220a1a141646154614460e039015013502]⟩,⟨2,0x1cbed,0x1011012000111,[.raw 2 0x1d77fd5 25 0x193419321930372e012b02210a1b02180215160e5515013502]⟩,⟨2,60590,0x110112000011,[.raw 2 0x35d7ff5 8 0x12f022404013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2782.length) := [(3672,0,0),(9693,0,1),(9018,0,2),(8397,0,3),(7679,0,4),(8801,0,5),(8832,0,6),(8899,0,7),(8787,0,8),(8726,0,9),(9247,0,10),(8667,0,11),(8453,0,12),(4084,1,1),(8483,1,2),(8633,1,3),(9595,1,4),(8403,1,5),(8465,1,6),(8378,1,7),(8291,1,8),(8403,1,9),(8198,1,10),(8640,1,11),(8832,1,12),(0x9a539,1,54),(4426,2,2),(8787,2,3),(9483,2,4),(8282,2,5),(8349,2,6),(8359,2,7),(7902,2,8),(7933,2,9),(8709,2,10),(8496,2,11),(9465,2,12),(0x518e8,2,36),(0x14b5e2,2,46),(4383,3,3),(8538,3,4),(8715,3,5),(8702,3,6),(8597,3,7),(8640,3,8),(8582,3,9),(8884,3,10),(8446,3,11),(8822,3,12),(0x25677,3,14),(0x27ec2,3,16),(29037,3,25),(0x38d24,3,34),(0x4a345c,3,47),(10611,3,51),(64505,3,55),(3774,4,4),(8800,4,5),(9038,4,6),(8672,4,7),(8806,4,8),(8845,4,9),(8865,4,10),(8872,4,11),(8954,4,12),(4330,5,5),(8568,5,6),(8831,5,7),(8783,5,8),(8781,5,9),(8629,5,10),(8742,5,11),(8440,5,12),(4252,6,6),(8712,6,7),(8502,6,8),(8503,6,9),(8721,6,10),(8649,6,11),(8680,6,12),(4306,7,7),(9019,7,8),(8934,7,9),(8594,7,10),(8409,7,11),(8014,7,12),(4546,8,8),(8947,8,9),(8603,8,10),(8707,8,11),(7871,8,12),(4426,9,9),(8803,9,10),(8483,9,11),(7845,9,12),(0xf76d6,9,36),(0x18e57e,9,46),(0x9119b,9,53),(4056,10,10),(9034,10,11),(9072,10,12),(3976,11,11),(8154,11,12),(29731,11,31),(4902,12,12),(0x1d72ba,12,45),(83538,12,48),(0x8529c,12,55),(35347,14,18),(0x73b92,14,36),(73820,14,46),(21585,16,43),(51474,16,51),(44864,18,31),(8085,18,43),(0x238f7,18,48),(0x5eaf4,18,52),(0xad83b,18,53),(66975,22,24),(0x19c30,22,51),(2239,23,43),(9377,24,31),(0x865b7,24,36),(98923,24,45),(0x551c4,24,46),(75691,24,48),(0x4df30,24,50),(0x781cd,24,54),(47132,25,29),(295,25,43),(53463,25,54),(8224,26,43),(0x493b5,26,46),(2289,28,43),(76061,29,31),(0x6836c,29,48),(0x117dce,29,53),(31606,31,54),(12721,31,55),(10861,33,43),(0x10dc4d,34,46),(0x19f226,36,47),(0xca617,36,49),(0x1cbadd,36,51),(0x120029,36,52),(0x10002c,36,55),(4027,40,43),(1217,41,43),(55,43,43),(15446,43,45),(18011,43,48),(39232,43,54),(0x18663b,45,50),(0x50042,45,51),(0x1febd3,45,54),(0x80806,45,55),(0x1359d0,46,51),(0x33d87,46,52),(0x8f0b3,47,54),(0xd7d21,48,50),(0x19ce26,48,55),(0x9fb3b,50,50),(0x9a564,50,51),(0x1a62a3,50,53),(0x18734,51,54),(0x9a609,52,54),(0xedd09,53,54),(0x131554,53,55),(0x23f51,55,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(269,![24,0,39,-10,-20,14,31,-40,19,20,-15,-29,-13]),(397,![23,-16,4,13,-5,-1,6,8,4,17,-34,40,22]),(859,![3,-7,-27,-5,-6,8,-1,15,24,21,-4,4,-40])]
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
theorem conclusion : AffineWireTree.Solves t2782 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2782

namespace W113Vega13.C08.N2783
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2783
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2783.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x2a206055e951d8,0x1100120111100,[.raw 2 0x17df55f 23 0x5035032b021f021a201802131e10040f200e5513013702]⟩,⟨2,0x27779c3235904a,0x1100102111100,[.raw 2 0x17df55f 33 0x4b354b340530032b0196240220021f0219021220111e10020f200e01a01b013702]⟩,⟨2,0x51d810200ca8a,0x100102111100,[.raw 2 0x37df55f 8 0x135020204012e02]⟩,⟨2,0x5190094cc2c482,0x100102111000,[.raw 2 0x37df57f 25 0x13502193419321930372e012b02210a1b02180215160e5515]⟩,⟨2,0x1b7a2cb97fcc56,0x11012000011,[.raw 2 0x3d77ff5 33 0x137024b354b340530032b0196240220021f0219021220111e10020f200e01a01b]⟩,⟨2,0x782ae7a8a4cc92,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0x63a578b1c5b650,0x111021000011,[.raw 2 0x357dff5 27 0x12f022d3505342d2d022b6424021f021928180210020f120e6917]⟩,⟨2,0x171f88fe96b01e,0x1000120111100,[.raw 2 0x1fdf55f 27 0x2d3505342d2d022b6424021f021928180210020f120e6917012f02]⟩,⟨2,0x1a26aa7274d058,0x11012000111,[.raw 2 0x3d77fd5 10 0x1370202040135020c04]⟩,⟨2,0x86bccc7901eee,0x1101001210011,[.raw 2 0x177ddf5 31 0x19b36019b35062b02de230421041a4a13021202117e0e060d02de17013202]⟩,⟨2,0xbf5f6a02ef0c,0x1011012000111,[.raw 2 0x1d77fd5 25 0x193419321930372e012b02210a1b02180215160e5515013502]⟩,⟨2,0x2981f6d6cc527c,0x1011010200111,[.raw 2 0x1d77fd5 27 0x1933082b022a012602de220a1a141646154614460e039015013502]⟩,⟨2,0xbcc814b42c71a,0x10112000011,[.raw 2 0x3dd7ff5 10 0x1370224040134020b04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2783.length) := [(0x62b1cdc1fa30acc,3,11),(0x50e90ab60122c8,3,16),(0x4a3bbf0679a5964,3,47),(0x418b6aeac02d90,3,53),(0x2ef4fc6768aec3c,9,53),(0x31c931c95295b08,11,31),(0x6de3abfb80827c,12,26),(0x4811b90898a6398,12,45),(0x51a2666a885aaee,12,51),(0x2dc26ec40e9f714,12,54),(0x735fad75dcb04,13,43),(0x86179a42234108,14,14),(0x22f2cdeb334ea0,14,18),(0xed028512981c50,14,29),(0xf6f22f2b2820,14,31),(0xb968453e59ab8c,14,36),(0x2b79ac690f3ce,14,43),(0xab284b9075800,14,46),(0xa9c9bcb2c751a4,14,48),(0x5c919ae16564d0,14,54),(0x569f8c13796b8,15,43),(0x28fb041a0d5e98,16,24),(0x84d2fb91882a4,16,43),(0x156e2f3f1d279fc,16,51),(0x4fd17eeeb36ad0,17,18),(0x102e9bbe003a28,17,31),(0xecf1b26f3951d8,17,36),(0xc4616617cce130,17,48),(0xab284b9075800,18,52),(0x12618033b385950,18,53),(0x9e6aa061d3b66,18,54),(0x79163281c6c58,19,43),(0xb8efeac597050,20,43),(0x134b099d6670484,22,36),(0x151e7f0a19bc4,22,43),(0x2ce3989c1bc2a0,24,27),(0x304e2e131fe90,24,31),(0xbadce6568d8108,24,36),(0x4f395efda2dd4,24,39),(0x4d49e351cca8,24,41),(0x9b40797900a4dc,24,50),(0xc935378aaf3636,24,54),(0x1177984e757e858,24,55),(0xab284b9075800,25,50),(0xab284b9075800,25,54),(0x53cb27b60e5d6,26,43),(0x1070bc6ac9fd5ae,26,54),(0x1f1fbb5ea20f7bc,29,36),(0x3fdedeefcaaca,29,43),(0x3c47cde7d34f94,29,45),(0x19499ec075e09c,29,46),(0x1ad44989580f248,29,48),(0x372353134e664a4,29,53),(0x1ee9f4fd793153c,29,55),(0x4619e822b619d4,32,36),(0xbabbaf83a24c8,33,43),(0xee10050fc9cb20,34,36),(0x370f8ec09d61e58,36,49),(0x185da51f08eac,40,43),(0x13a5e6f26847e,40,55),(0x4a8ff25f28be,41,43),(0x26170b0cc4208,42,52),(0x1616fca4a65400,42,55),(0x2ca8b1d0a2c5,43,43),(0x4601a952963c1ac,45,50),(0x1a665f1125b64c,45,51),(0x337aaaf7749460f,45,54),(0x22859f0f1061394,48,50),(0x12caa3199fe5c20,50,51),(0xe3ff9999c275ba,50,53),(0x1eb338dac2f04e,52,54),(0xaec78efec7372a,53,54),(0x20e94b431e47f0c,55,55)]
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
theorem conclusion : AffineWireTree.Solves t2783 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2783

namespace W113Vega13.C08.N2785
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2785
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2785.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x9b29e4,0x101102111000,[.raw 2 0x375f57f 10 0x12c0201360130012e06]⟩,⟨2,0x2c8824,0x100102111000,[.raw 2 0x37df57f 25 0x13502193419321930372e012b02210a1b02180215160e5515]⟩,⟨2,0xd91c8e,0x100101211000,[.raw 2 0x37ddd7f 27 0x135021933082b022a012602de220a1a141646154614460e039015]⟩,⟨2,0x17ccbbd1,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0x2e13a72,0x1010012000111,[.raw 2 0x1df7fd5 10 0x1360130012e06012c02]⟩,⟨2,0x5c46eb0,0x111021000011,[.raw 2 0x357dff5 33 0x12f025a364b3546304b2d032b019624081f0819681806170e100e0d500c02a71b]⟩,⟨2,0x4a8a4b2,0x111012000011,[.raw 2 0x3577ff5 8 0x12f020134022404]⟩,⟨2,0xee73f8c,0x1000120111100,[.raw 2 0x1fdf55f 33 0x5a364b3546304b2d032b019624081f0819681806170e100e0d500c02a71b012f02]⟩,⟨2,0x5f7b239,0x1011012000111,[.raw 2 0x1d77fd5 25 0x193419321930372e012b02210a1b02180215160e5515013502]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2785.length) := [(38040,0,0),(76983,0,1),(76841,0,2),(76623,0,3),(76113,0,4),(76460,0,5),(75832,0,6),(76382,0,7),(76340,0,8),(76186,0,9),(77017,0,10),(76275,0,11),(75890,0,12),(38434,1,1),(76742,1,2),(76737,1,3),(76375,1,4),(76480,1,5),(76495,1,6),(76321,1,7),(76016,1,8),(77017,1,9),(76574,1,10),(76576,1,11),(75781,1,12),(0xb4ca402,1,29),(38013,2,2),(76500,2,3),(76837,2,4),(76886,2,5),(76225,2,6),(76085,2,7),(76445,2,8),(76870,2,9),(76734,2,10),(75426,2,11),(75551,2,12),(38187,3,3),(76885,3,4),(75718,3,5),(75691,3,6),(76897,3,7),(75856,3,8),(75522,3,9),(77279,3,10),(76880,3,11),(0x1ceb1f38,3,12),(0x4eb1999,3,24),(0xf009a88,3,34),(0x611da504,3,48),(0x1fa4fc9d,3,51),(38229,4,4),(76040,4,5),(76602,4,6),(76314,4,7),(76343,4,8),(76047,4,9),(76313,4,10),(76738,4,11),(76771,4,12),(38244,5,5),(76207,5,6),(76865,5,7),(76636,5,8),(76281,5,9),(76684,5,10),(76779,5,11),(76549,5,12),(37573,6,6),(77344,6,7),(76866,6,8),(74889,6,9),(77545,6,10),(76251,6,11),(77119,6,12),(38162,7,7),(76516,7,8),(77375,7,9),(75933,7,10),(76471,7,11),(76644,7,12),(0x25d9032,7,43),(38488,8,8),(76431,8,9),(76194,8,10),(76547,8,11),(76971,8,12),(37666,9,9),(77801,9,10),(76613,9,11),(76313,9,12),(0x1f2797be3,9,46),(0x18684111,9,48),(37922,10,10),(76408,10,11),(75833,10,12),(38265,11,11),(76831,11,12),(0xd41ba41,11,46),(38955,12,12),(0x323a8095,12,46),(0xfdb314ed,12,48),(0x189832f,13,43),(0x38fddcd,14,18),(0x30cfd3df,14,36),(0x96a339d,14,46),(0x4bc58a,15,43),(0x3e134fe,18,43),(0x2260777a,18,47),(0x47c113d,18,48),(0x49b6661,18,51),(0x4b816deb,18,53),(0x1bd743d6,18,54),(0xce7647,19,55),(0xcfacb4,20,43),(0x77dcaa,20,48),(0x5a098d6,20,51),(0x160bbe6,20,52),(0x2b4d5064,20,53),(0x5f25b42,22,24),(0x2cd0bf,22,43),(0xae75191,22,51),(0xddfcfdf,24,36),(0x3458f9,24,43),(0x18b739d9,24,46),(0x42c10505,24,48),(0x27877367,24,50),(0x1338ffea,24,53),(0x3aeabcb,24,54),(0x24261fa,25,29),(0x288f436,26,29),(0x16803e,26,43),(0xea0f58,27,43),(0x6914d,28,43),(0x8aa1042,29,46),(0x56118f5a,29,48),(0x8fbc48c,29,52),(0x63bb5a9b,29,53),(0x3f8ed357,29,54),(0x69da20f,31,34),(0x292118a9,34,46),(0x6ee26e0e,34,48),(0xe574973,34,53),(0x5e112ea7,36,45),(0x168b8ac,36,47),(0xeb1f5c45,36,51),(0x50dc7a3,36,52),(0x39c65baa,36,53),(0x6bcd8289,36,54),(0x10843ec7,36,55),(0x26931,40,43),(0x9d916f,40,48),(61064,41,43),(0x543d3c,42,47),(0x24ddee,42,53),(0x21fc45,43,55),(0x24c2c9d6,46,47),(0x99e2dfb,46,51),(0x23c84ddd,46,55),(0x19c362e1,48,50),(0x5f2dfef,48,55),(0x4ff6a8b,51,55),(0x42feed5,53,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x269f7,![15,2,24,-11,-14,19,26,-32,19,36,-8,-31,-40]),(0xc834b,![22,-16,29,0,-5,-15,24,-1,6,10,-40,38,24]),(0x2029a,![4,26,-15,39,-2,21,-10,-15,-4,34,4,-34,-40]),(0xe1883f7,![1,-1,0,0,-1,-1,1,0,0,-1,1,4,-4]),(0x3ac19,![11,-5,2,22,-2,15,39,-25,-5,40,-23,-13,-18]),(0x40912,![9,-17,-1,-26,-2,-2,15,-4,17,5,-30,40,30]),(8755,![4,18,2,-11,-15,26,-36,13,-7,9,18,-31,-40]),(0x2322c6,![11,-9,-3,-1,1,-2,40,-24,10,30,-30,25,9]),(0x310be,![14,33,-2,35,-6,7,-10,-17,-18,33,8,-2,-40])]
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
theorem conclusion : AffineWireTree.Solves t2785 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2785

namespace W113Vega13.C08.N2786
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2786
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2786.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,42447,0x1001102111000,[.raw 2 0x1f5f57f 14 0x137020902030601360130012f06]⟩,⟨2,51627,0x1000102111100,[.raw 2 0x1fdf55f 29 0x3737323414321430012b0221141f021802160a110210280c6419012f02]⟩,⟨2,0x3089a,0x1000120111100,[.raw 2 0x1fdf55f 29 0x23370a360f350a340f2d022b0e1f041a22181210020e040d5f19012f02]⟩,⟨2,0x4d546,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,86802,0x110012000111,[.raw 2 0x35f7fd5 14 0x1360130012f0601370209020306]⟩,⟨2,58172,0x110012001111,[.raw 2 0x35f7f55 14 0x1360130012f0203080137020904]⟩,⟨2,0x1de60,0x111021000011,[.raw 2 0x357dff5 29 0x12f0223370a360f350a340f2d022b0e1f041a22181210020e040d5f19]⟩,⟨2,15850,0x1010012000111,[.raw 2 0x1df7fd5 10 0x1360130012e06012c02]⟩,⟨2,0x1a24e,0x1010010200111,[.raw 2 0x1df7fd5 11 0x192d012b012a1907012c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2786.length) := [(14475,0,0),(28035,0,1),(28325,0,2),(27668,0,3),(28454,0,4),(28108,0,5),(28160,0,6),(27955,0,7),(28419,0,8),(28185,0,9),(27631,0,10),(28213,0,11),(27655,0,12),(14116,1,1),(28426,1,2),(28235,1,3),(27927,1,4),(28119,1,5),(28157,1,6),(28212,1,7),(28226,1,8),(28044,1,9),(28162,1,10),(28324,1,11),(28130,1,12),(14242,2,2),(27657,2,3),(27558,2,4),(28794,2,5),(28438,2,6),(27978,2,7),(28852,2,8),(29338,2,9),(27374,2,10),(28103,2,11),(27840,2,12),(14108,3,3),(27995,3,4),(28470,3,5),(28165,3,6),(28237,3,7),(28044,3,8),(0x2d617e,3,9),(28396,3,10),(27694,3,11),(28480,3,12),(0x3f886,3,20),(0x8825e,3,24),(26268,3,27),(82304,3,39),(0x31657,3,43),(0x1023fc,3,50),(0x6359f,3,51),(35081,3,52),(0x4b915,3,55),(14368,4,4),(28026,4,5),(28081,4,6),(28056,4,7),(27856,4,8),(27997,4,9),(28290,4,10),(27840,4,11),(28195,4,12),(13902,5,5),(28115,5,6),(28262,5,7),(28187,5,8),(27454,5,9),(28206,5,10),(28754,5,11),(28082,5,12),(14020,6,6),(28220,6,7),(28282,6,8),(27992,6,9),(28085,6,10),(28217,6,11),(27947,6,12),(14071,7,7),(28066,7,8),(28384,7,9),(28216,7,10),(28063,7,11),(28368,7,12),(14272,8,8),(28242,8,9),(27651,8,10),(28603,8,11),(27871,8,12),(13372,9,9),(28278,9,10),(29207,9,11),(27808,9,12),(0x364e4c,9,46),(0x561f6,9,55),(14358,10,10),(27652,10,11),(28738,10,12),(44371,10,43),(13849,11,11),(27907,11,12),(0xc785a,11,31),(0xfea92,11,54),(0xaebb5,11,55),(14157,12,12),(0x2426e9,12,34),(0x18bd2,12,43),(83759,12,47),(0x1ffa90,12,48),(0x1c7a1c,12,53),(4221,13,43),(55494,14,18),(18139,14,19),(0x39203,14,29),(0x1a587,14,36),(0x36973,14,47),(26269,16,43),(0x616bc,16,45),(0x43e99,16,48),(6256,18,19),(0x24c72,18,47),(0xb3802,18,53),(84279,18,55),(6261,20,43),(0x9589f,20,45),(98567,20,47),(0x20615,20,48),(0xa26ac,20,51),(80925,22,24),(46852,22,46),(13042,22,51),(24390,24,31),(0x1c522,24,45),(0xbf5ee,24,48),(0x64ff7,24,50),(0x29290,24,53),(0x1ae49,24,54),(0x3eb26,24,55),(14980,26,29),(18517,26,43),(0x945eb,29,35),(19891,29,43),(0xa595a,29,48),(81574,29,52),(0x110ae7,29,53),(0x6afbd,29,54),(0x26a1b,29,55),(41750,31,31),(43921,31,47),(91005,31,51),(14377,34,51),(0x90e53,34,55),(37151,36,43),(0xcf798,36,47),(0x259990,36,51),(0xb34f3,36,53),(0x19ab49,36,54),(358,40,43),(6841,40,48),(2674,41,43),(606,43,43),(23922,43,46),(0x81174,46,46),(0x1dfff,46,48),(0x22908,48,50),(0x3fa73,48,51),(0x1bf15,48,55),(95797,50,51)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(367,![26,5,40,-18,-16,7,8,-7,31,15,-38,22,-27]),(1907,![8,-1,-1,8,5,-7,23,-20,-17,11,-17,26,40]),(493,![0,4,-23,-15,-1,21,4,-6,4,40,-9,-25,4])]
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
theorem conclusion : AffineWireTree.Solves t2786 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2786

namespace W113Vega13.C08
open QuadraticCertificate FlatCases
theorem solve2786 : AffineWireTree.Solves t2786 goal := N2786.conclusion
theorem solve2785 : AffineWireTree.Solves t2785 goal := N2785.conclusion
theorem solve2784 : AffineWireTree.Solves t2784 goal := AffineWireTree.combine t2784 l2784 goal solve2785 solve2786
theorem solve2783 : AffineWireTree.Solves t2783 goal := N2783.conclusion
theorem solve2782 : AffineWireTree.Solves t2782 goal := N2782.conclusion
theorem solve2781 : AffineWireTree.Solves t2781 goal := AffineWireTree.combine t2781 l2781 goal solve2782 solve2783
theorem solve2780 : AffineWireTree.Solves t2780 goal := AffineWireTree.combine t2780 l2780 goal solve2781 solve2784
theorem solve2779 : AffineWireTree.Solves t2779 goal := N2779.conclusion
theorem solve2778 : AffineWireTree.Solves t2778 goal := N2778.conclusion
theorem solve2777 : AffineWireTree.Solves t2777 goal := AffineWireTree.combine t2777 l2777 goal solve2778 solve2779
theorem solve2776 : AffineWireTree.Solves t2776 goal := N2776.conclusion
theorem solve2775 : AffineWireTree.Solves t2775 goal := N2775.conclusion
theorem solve2774 : AffineWireTree.Solves t2774 goal := AffineWireTree.combine t2774 l2774 goal solve2775 solve2776
theorem solve2773 : AffineWireTree.Solves t2773 goal := AffineWireTree.combine t2773 l2773 goal solve2774 solve2777
theorem solve2772 : AffineWireTree.Solves t2772 goal := N2772.conclusion
theorem solve2771 : AffineWireTree.Solves t2771 goal := N2771.conclusion
theorem solve2770 : AffineWireTree.Solves t2770 goal := AffineWireTree.combine t2770 l2770 goal solve2771 solve2772
theorem solve2769 : AffineWireTree.Solves t2769 goal := AffineWireTree.combine t2769 l2769 goal solve2770 solve2773
theorem solve2768 : AffineWireTree.Solves t2768 goal := N2768.conclusion
theorem solve2767 : AffineWireTree.Solves t2767 goal := N2767.conclusion
theorem solve2766 : AffineWireTree.Solves t2766 goal := N2766.conclusion
theorem solve2765 : AffineWireTree.Solves t2765 goal := AffineWireTree.combine t2765 l2765 goal solve2766 solve2767
theorem solve2764 : AffineWireTree.Solves t2764 goal := AffineWireTree.combine t2764 l2764 goal solve2765 solve2768
theorem solve2763 : AffineWireTree.Solves t2763 goal := AffineWireTree.combine t2763 l2763 goal solve2764 solve2769
theorem solve2762 : AffineWireTree.Solves t2762 goal := N2762.conclusion
theorem solve2761 : AffineWireTree.Solves t2761 goal := N2761.conclusion
theorem solve2760 : AffineWireTree.Solves t2760 goal := AffineWireTree.combine t2760 l2760 goal solve2761 solve2762
theorem solve2759 : AffineWireTree.Solves t2759 goal := N2759.conclusion
theorem solve2758 : AffineWireTree.Solves t2758 goal := N2758.conclusion
theorem solve2757 : AffineWireTree.Solves t2757 goal := N2757.conclusion
theorem solve2756 : AffineWireTree.Solves t2756 goal := AffineWireTree.combine t2756 l2756 goal solve2757 solve2758
theorem solve2755 : AffineWireTree.Solves t2755 goal := AffineWireTree.combine t2755 l2755 goal solve2756 solve2759
theorem solve2754 : AffineWireTree.Solves t2754 goal := AffineWireTree.combine t2754 l2754 goal solve2755 solve2760
theorem solve2753 : AffineWireTree.Solves t2753 goal := AffineWireTree.combine t2753 l2753 goal solve2754 solve2763
theorem solve2752 : AffineWireTree.Solves t2752 goal := N2752.conclusion
theorem solve2751 : AffineWireTree.Solves t2751 goal := N2751.conclusion
theorem solve2750 : AffineWireTree.Solves t2750 goal := AffineWireTree.combine t2750 l2750 goal solve2751 solve2752
theorem solve2749 : AffineWireTree.Solves t2749 goal := AffineWireTree.combine t2749 l2749 goal solve2750 solve2753
theorem solve2748 : AffineWireTree.Solves t2748 goal := AffineWireTree.combine t2748 l2748 goal solve2749 solve2780
theorem solve2747 : AffineWireTree.Solves t2747 goal := N2747.conclusion
theorem solve2746 : AffineWireTree.Solves t2746 goal := N2746.conclusion
theorem solve2745 : AffineWireTree.Solves t2745 goal := N2745.conclusion
theorem solve2744 : AffineWireTree.Solves t2744 goal := N2744.conclusion
theorem solve2743 : AffineWireTree.Solves t2743 goal := AffineWireTree.combine t2743 l2743 goal solve2744 solve2745
theorem solve2742 : AffineWireTree.Solves t2742 goal := AffineWireTree.combine t2742 l2742 goal solve2743 solve2746
theorem solve2741 : AffineWireTree.Solves t2741 goal := AffineWireTree.combine t2741 l2741 goal solve2742 solve2747
theorem solve2740 : AffineWireTree.Solves t2740 goal := N2740.conclusion
theorem solve2739 : AffineWireTree.Solves t2739 goal := N2739.conclusion
theorem solve2738 : AffineWireTree.Solves t2738 goal := N2738.conclusion
theorem solve2737 : AffineWireTree.Solves t2737 goal := AffineWireTree.combine t2737 l2737 goal solve2738 solve2739
theorem solve2736 : AffineWireTree.Solves t2736 goal := N2736.conclusion
theorem solve2735 : AffineWireTree.Solves t2735 goal := N2735.conclusion
theorem solve2734 : AffineWireTree.Solves t2734 goal := AffineWireTree.combine t2734 l2734 goal solve2735 solve2736
theorem solve2733 : AffineWireTree.Solves t2733 goal := AffineWireTree.combine t2733 l2733 goal solve2734 solve2737
theorem solve2732 : AffineWireTree.Solves t2732 goal := AffineWireTree.combine t2732 l2732 goal solve2733 solve2740
theorem solve2731 : AffineWireTree.Solves t2731 goal := AffineWireTree.combine t2731 l2731 goal solve2732 solve2741
theorem solve2730 : AffineWireTree.Solves t2730 goal := N2730.conclusion
theorem solve2729 : AffineWireTree.Solves t2729 goal := AffineWireTree.combine t2729 l2729 goal solve2730 solve2731
theorem solve2728 : AffineWireTree.Solves t2728 goal := N2728.conclusion
theorem solve2727 : AffineWireTree.Solves t2727 goal := N2727.conclusion
theorem solve2726 : AffineWireTree.Solves t2726 goal := N2726.conclusion
theorem solve2725 : AffineWireTree.Solves t2725 goal := AffineWireTree.combine t2725 l2725 goal solve2726 solve2727
theorem solve2724 : AffineWireTree.Solves t2724 goal := AffineWireTree.combine t2724 l2724 goal solve2725 solve2728
theorem solve2723 : AffineWireTree.Solves t2723 goal := AffineWireTree.combine t2723 l2723 goal solve2724 solve2729
theorem solve2722 : AffineWireTree.Solves t2722 goal := N2722.conclusion
theorem solve2721 : AffineWireTree.Solves t2721 goal := N2721.conclusion
theorem solve2720 : AffineWireTree.Solves t2720 goal := N2720.conclusion
theorem solve2719 : AffineWireTree.Solves t2719 goal := AffineWireTree.combine t2719 l2719 goal solve2720 solve2721
theorem solve2718 : AffineWireTree.Solves t2718 goal := N2718.conclusion
theorem solve2717 : AffineWireTree.Solves t2717 goal := N2717.conclusion
theorem solve2716 : AffineWireTree.Solves t2716 goal := AffineWireTree.combine t2716 l2716 goal solve2717 solve2718
theorem solve2715 : AffineWireTree.Solves t2715 goal := N2715.conclusion
theorem solve2714 : AffineWireTree.Solves t2714 goal := AffineWireTree.combine t2714 l2714 goal solve2715 solve2716
theorem solve2713 : AffineWireTree.Solves t2713 goal := AffineWireTree.combine t2713 l2713 goal solve2714 solve2719
theorem solve2712 : AffineWireTree.Solves t2712 goal := N2712.conclusion
theorem solve2711 : AffineWireTree.Solves t2711 goal := N2711.conclusion
theorem solve2710 : AffineWireTree.Solves t2710 goal := AffineWireTree.combine t2710 l2710 goal solve2711 solve2712
theorem solve2709 : AffineWireTree.Solves t2709 goal := N2709.conclusion
theorem solve2708 : AffineWireTree.Solves t2708 goal := N2708.conclusion
theorem solve2707 : AffineWireTree.Solves t2707 goal := AffineWireTree.combine t2707 l2707 goal solve2708 solve2709
theorem solve2706 : AffineWireTree.Solves t2706 goal := AffineWireTree.combine t2706 l2706 goal solve2707 solve2710
theorem solve2705 : AffineWireTree.Solves t2705 goal := AffineWireTree.combine t2705 l2705 goal solve2706 solve2713
theorem solve2704 : AffineWireTree.Solves t2704 goal := AffineWireTree.combine t2704 l2704 goal solve2705 solve2722
theorem solve2703 : AffineWireTree.Solves t2703 goal := N2703.conclusion
theorem solve2702 : AffineWireTree.Solves t2702 goal := N2702.conclusion
theorem solve2701 : AffineWireTree.Solves t2701 goal := N2701.conclusion
theorem solve2700 : AffineWireTree.Solves t2700 goal := N2700.conclusion
theorem solve2699 : AffineWireTree.Solves t2699 goal := AffineWireTree.combine t2699 l2699 goal solve2700 solve2701
theorem solve2698 : AffineWireTree.Solves t2698 goal := AffineWireTree.combine t2698 l2698 goal solve2699 solve2702
theorem solve2697 : AffineWireTree.Solves t2697 goal := N2697.conclusion
theorem solve2696 : AffineWireTree.Solves t2696 goal := N2696.conclusion
theorem solve2695 : AffineWireTree.Solves t2695 goal := AffineWireTree.combine t2695 l2695 goal solve2696 solve2697
theorem solve2694 : AffineWireTree.Solves t2694 goal := N2694.conclusion
theorem solve2693 : AffineWireTree.Solves t2693 goal := AffineWireTree.combine t2693 l2693 goal solve2694 solve2695
theorem solve2692 : AffineWireTree.Solves t2692 goal := AffineWireTree.combine t2692 l2692 goal solve2693 solve2698
theorem solve2691 : AffineWireTree.Solves t2691 goal := AffineWireTree.combine t2691 l2691 goal solve2692 solve2703
theorem solve2690 : AffineWireTree.Solves t2690 goal := AffineWireTree.combine t2690 l2690 goal solve2691 solve2704
theorem solve2689 : AffineWireTree.Solves t2689 goal := AffineWireTree.combine t2689 l2689 goal solve2690 solve2723
theorem solve2688 : AffineWireTree.Solves t2688 goal := AffineWireTree.combine t2688 l2688 goal solve2689 solve2748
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

theorem solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H4_R1_H2_R1.H3 := by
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
    have v1213 : Valid t1213 x := by
      refine push_valid 38 t1212 ⟨l1212, false⟩ x v1212 ?_
      change 0 ≤ evalLinear l1212 x
      rw [e1212]
      exact hpos 5294 (by decide)
    have e1213 : evalLinear l1213 x = signedMass w 2364 := eval_mask w 2364 l1213 (by decide +kernel)
    have v2139 : Valid t2139 x := by
      refine push_valid 38 t1213 ⟨negLinear l1213, true⟩ x v1213 ?_
      change 0 < evalLinear (negLinear l1213) x
      rw [evalLinear_neg, e1213]
      exact neg_pos.mpr (hneg 2364 (by decide))
    have e2139 : evalLinear l2139 x = signedMass w 4412 := eval_mask w 4412 l2139 (by decide +kernel)
    have v2383 : Valid t2383 x := by
      refine push_valid 38 t2139 ⟨negLinear l2139, true⟩ x v2139 ?_
      change 0 < evalLinear (negLinear l2139) x
      rw [evalLinear_neg, e2139]
      exact neg_pos.mpr (hneg 4412 (by decide))
    have e2383 : evalLinear l2383 x = signedMass w 4414 := eval_mask w 4414 l2383 (by decide +kernel)
    have v2384 : Valid t2384 x := by
      refine push_valid 38 t2383 ⟨l2383, false⟩ x v2383 ?_
      change 0 ≤ evalLinear l2383 x
      rw [e2383]
      exact hpos 4414 (by decide)
    have e2384 : evalLinear l2384 x = signedMass w 4691 := eval_mask w 4691 l2384 (by decide +kernel)
    have v2408 : Valid t2408 x := by
      refine push_valid 38 t2384 ⟨negLinear l2384, true⟩ x v2384 ?_
      change 0 < evalLinear (negLinear l2384) x
      rw [evalLinear_neg, e2384]
      exact neg_pos.mpr (hneg 4691 (by decide))
    have e2408 : evalLinear l2408 x = signedMass w 6739 := eval_mask w 6739 l2408 (by decide +kernel)
    have v2514 : Valid t2514 x := by
      refine push_valid 38 t2408 ⟨negLinear l2408, true⟩ x v2408 ?_
      change 0 < evalLinear (negLinear l2408) x
      rw [evalLinear_neg, e2408]
      exact neg_pos.mpr (hneg 6739 (by decide))
    have e2514 : evalLinear l2514 x = signedMass w 4781 := eval_mask w 4781 l2514 (by decide +kernel)
    have v2688 : Valid t2688 x := by
      refine push_valid 38 t2514 ⟨negLinear l2514, true⟩ x v2514 ?_
      change 0 < evalLinear (negLinear l2514) x
      rw [evalLinear_neg, e2514]
      exact neg_pos.mpr (hneg 4781 (by decide))
    exact solve2688 x (fun j => hw.nonneg _) (weights_mass w hw) v2688
  obtain ⟨s, h0, hm, he⟩ := hs
  refine ⟨s, h0, hm, ?_⟩
  rw [quadratic_eq_classical] at he
  exact he
end W113Vega13.PhysicalCase

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H4_R1_H2_R1.H3 := W113Vega13.PhysicalCase.solution
