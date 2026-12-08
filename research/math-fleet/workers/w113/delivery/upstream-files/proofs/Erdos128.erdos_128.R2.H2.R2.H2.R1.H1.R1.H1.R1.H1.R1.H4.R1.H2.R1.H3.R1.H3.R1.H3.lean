import OMAReductions.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1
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
def t5985 := AffineClosure.negative t3089 l3089
def l5985 : Linear 13 := ![1,1,-1,-1,1,-1,1,1,-1,1,-1,-1,1]
def t5986 := AffineClosure.positive t5985 l5985
def l5986 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,1]
def t6680 := AffineClosure.negative t5986 l5986
def l6680 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,-1]
def t6681 := AffineClosure.positive t6680 l6680
def l6681 : Linear 13 := ![1,1,-1,1,-1,-1,1,1,-1,1,1,-1,1]
def t6839 := AffineClosure.negative t6681 l6681
def l6839 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,-1,1,1,-1]
def t6840 := AffineClosure.positive t6839 l6839
def l6840 : Linear 13 := ![-1,1,1,1,-1,1,-1,1,-1,-1,1,-1,1]
def t6841 := AffineClosure.positive t6840 l6840
def l6841 : Linear 13 := ![1,1,1,1,-1,-1,1,-1,1,-1,1,1,-1]
def t6842 := AffineClosure.positive t6841 l6841
def l6842 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,1,1,-1,1]
def t6843 := AffineClosure.positive t6842 l6842
def l6843 : Linear 13 := ![-1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,1]
def t6844 := AffineClosure.positive t6843 l6843
def t6845 := AffineClosure.negative t6843 l6843
def t6846 := AffineClosure.negative t6842 l6842
def t6847 := AffineClosure.negative t6841 l6841
def l6847 : Linear 13 := ![-1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,-1]
def t6848 := AffineClosure.positive t6847 l6847
def t6849 := AffineClosure.negative t6847 l6847
def t6850 := AffineClosure.negative t6840 l6840
def l6850 : Linear 13 := ![1,1,1,1,-1,-1,1,1,-1,-1,1,-1,1]
def t6851 := AffineClosure.positive t6850 l6850
def l6851 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,-1,-1,1,1]
def t6852 := AffineClosure.positive t6851 l6851
def l6852 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,-1,-1,1,-1]
def t6853 := AffineClosure.positive t6852 l6852
def t6854 := AffineClosure.negative t6852 l6852
def l6854 : Linear 13 := ![1,1,-1,1,1,-1,1,1,-1,1,-1,-1,-1]
def t6855 := AffineClosure.positive t6854 l6854
def t6856 := AffineClosure.negative t6854 l6854
def l6856 : Linear 13 := ![-1,-1,1,1,1,-1,1,-1,1,-1,1,1,-1]
def t6857 := AffineClosure.positive t6856 l6856
def t6858 := AffineClosure.negative t6856 l6856
def t6859 := AffineClosure.negative t6851 l6851
def l6859 : Linear 13 := ![-1,1,-1,-1,1,1,1,-1,1,1,-1,-1,1]
def t6860 := AffineClosure.positive t6859 l6859
def l6860 : Linear 13 := ![-1,-1,1,-1,1,1,-1,1,-1,1,-1,-1,1]
def t6861 := AffineClosure.positive t6860 l6860
def l6861 : Linear 13 := ![1,-1,-1,1,1,-1,1,1,-1,1,-1,-1,1]
def t6862 := AffineClosure.positive t6861 l6861
def t6863 := AffineClosure.negative t6861 l6861
def t6864 := AffineClosure.negative t6860 l6860
def t6865 := AffineClosure.negative t6859 l6859
def l6865 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,-1,1,1,1,-1]
def t6866 := AffineClosure.positive t6865 l6865
def l6866 : Linear 13 := ![1,-1,1,-1,-1,-1,1,-1,1,-1,1,1,-1]
def t6867 := AffineClosure.positive t6866 l6866
def t6868 := AffineClosure.negative t6866 l6866
def t6869 := AffineClosure.negative t6865 l6865
def t6870 := AffineClosure.negative t6850 l6850
def l6870 : Linear 13 := ![-1,-1,1,1,1,-1,1,-1,1,-1,1,1,-1]
def t6871 := AffineClosure.positive t6870 l6870
def l6871 : Linear 13 := ![1,-1,1,1,1,-1,1,-1,1,-1,-1,1,1]
def t6872 := AffineClosure.positive t6871 l6871
def l6872 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,-1,-1,1,1]
def t6873 := AffineClosure.positive t6872 l6872
def t6874 := AffineClosure.negative t6872 l6872
def t6875 := AffineClosure.negative t6871 l6871
def t6876 := AffineClosure.negative t6870 l6870
def t6877 := AffineClosure.negative t6839 l6839
def l6877 : Linear 13 := ![-1,1,1,-1,-1,1,-1,1,-1,1,-1,-1,1]
def t6878 := AffineClosure.positive t6877 l6877
def l6878 : Linear 13 := ![1,1,-1,-1,-1,-1,1,1,-1,-1,1,1,1]
def t6879 := AffineClosure.positive t6878 l6878
def l6879 : Linear 13 := ![1,1,1,-1,-1,-1,1,-1,1,-1,1,1,-1]
def t6880 := AffineClosure.positive t6879 l6879
def l6880 : Linear 13 := ![-1,1,-1,1,1,1,1,-1,1,-1,-1,-1,-1]
def t6881 := AffineClosure.positive t6880 l6880
def l6881 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,1]
def t6882 := AffineClosure.positive t6881 l6881
def t6883 := AffineClosure.negative t6881 l6881
def t6884 := AffineClosure.negative t6880 l6880
def t6885 := AffineClosure.negative t6879 l6879
def l6885 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t6886 := AffineClosure.positive t6885 l6885
def t6887 := AffineClosure.negative t6885 l6885
def t6888 := AffineClosure.negative t6878 l6878
def l6888 : Linear 13 := ![-1,1,1,-1,-1,1,-1,1,-1,1,-1,-1,-1]
def t6889 := AffineClosure.positive t6888 l6888
def l6889 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,1,-1,1,1]
def t6890 := AffineClosure.positive t6889 l6889
def l6890 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,1]
def t6891 := AffineClosure.positive t6890 l6890
def l6891 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,1,-1,1,-1]
def t6892 := AffineClosure.positive t6891 l6891
def l6892 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,-1]
def t6893 := AffineClosure.positive t6892 l6892
def l6893 : Linear 13 := ![-1,1,1,1,-1,1,-1,1,-1,-1,1,-1,-1]
def t6894 := AffineClosure.positive t6893 l6893
def t6895 := AffineClosure.negative t6893 l6893
def t6896 := AffineClosure.negative t6892 l6892
def t6897 := AffineClosure.negative t6891 l6891
def l6897 : Linear 13 := ![-1,1,1,-1,-1,-1,1,1,-1,1,1,-1,1]
def t6898 := AffineClosure.positive t6897 l6897
def l6898 : Linear 13 := ![1,-1,-1,1,1,1,-1,-1,1,1,-1,-1,1]
def t6899 := AffineClosure.positive t6898 l6898
def t6900 := AffineClosure.negative t6898 l6898
def t6901 := AffineClosure.negative t6897 l6897
def l6901 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,-1]
def t6902 := AffineClosure.positive t6901 l6901
def l6902 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,-1,1]
def t6903 := AffineClosure.positive t6902 l6902
def t6904 := AffineClosure.negative t6902 l6902
def t6905 := AffineClosure.negative t6901 l6901
def t6906 := AffineClosure.negative t6890 l6890
def t6907 := AffineClosure.negative t6889 l6889
def l6907 : Linear 13 := ![-1,1,1,1,-1,1,-1,1,-1,-1,1,-1,1]
def t6908 := AffineClosure.positive t6907 l6907
def l6908 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,1]
def t6909 := AffineClosure.positive t6908 l6908
def l6909 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,-1]
def t6910 := AffineClosure.positive t6909 l6909
def l6910 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,1,-1,1,1,-1]
def t6911 := AffineClosure.positive t6910 l6910
def l6911 : Linear 13 := ![-1,-1,1,1,-1,1,1,1,-1,1,-1,-1,1]
def t6912 := AffineClosure.positive t6911 l6911
def t6913 := AffineClosure.negative t6911 l6911
def t6914 := AffineClosure.negative t6910 l6910
def t6915 := AffineClosure.negative t6909 l6909
def t6916 := AffineClosure.negative t6908 l6908
def t6917 := AffineClosure.negative t6907 l6907
def l6917 : Linear 13 := ![-1,-1,1,-1,-1,1,1,1,-1,1,-1,-1,1]
def t6918 := AffineClosure.positive t6917 l6917
def t6919 := AffineClosure.negative t6917 l6917
def l6919 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,1,-1,1]
def t6920 := AffineClosure.positive t6919 l6919
def t6921 := AffineClosure.negative t6919 l6919
def t6922 := AffineClosure.negative t6888 l6888
def l6922 : Linear 13 := ![1,1,1,1,-1,-1,-1,-1,-1,1,1,1,1]
def t6923 := AffineClosure.positive t6922 l6922
def l6923 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,1,-1,1,1]
def t6924 := AffineClosure.positive t6923 l6923
def l6924 : Linear 13 := ![-1,-1,-1,1,1,1,-1,1,-1,1,-1,-1,1]
def t6925 := AffineClosure.positive t6924 l6924
def t6926 := AffineClosure.negative t6924 l6924
def t6927 := AffineClosure.negative t6923 l6923
def l6927 : Linear 13 := ![-1,1,1,1,-1,1,-1,1,-1,-1,1,-1,1]
def t6928 := AffineClosure.positive t6927 l6927
def t6929 := AffineClosure.negative t6927 l6927
def t6930 := AffineClosure.negative t6922 l6922
def t6931 := AffineClosure.negative t6877 l6877
def l6931 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,1,1,-1,1]
def t6932 := AffineClosure.positive t6931 l6931
def l6932 : Linear 13 := ![-1,1,1,1,-1,-1,1,1,-1,-1,1,1,-1]
def t6933 := AffineClosure.positive t6932 l6932
def l6933 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,1,-1,1,1]
def t6934 := AffineClosure.positive t6933 l6933
def l6934 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,-1,1,1,-1]
def t6935 := AffineClosure.positive t6934 l6934
def l6935 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t6936 := AffineClosure.positive t6935 l6935
def t6937 := AffineClosure.negative t6935 l6935
def t6938 := AffineClosure.negative t6934 l6934
def t6939 := AffineClosure.negative t6933 l6933
def l6939 : Linear 13 := ![-1,1,1,1,-1,1,-1,1,-1,-1,1,-1,1]
def t6940 := AffineClosure.positive t6939 l6939
def l6940 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,1]
def t6941 := AffineClosure.positive t6940 l6940
def t6942 := AffineClosure.negative t6940 l6940
def t6943 := AffineClosure.negative t6939 l6939
def t6944 := AffineClosure.negative t6932 l6932
def l6944 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,1]
def t6945 := AffineClosure.positive t6944 l6944
def l6945 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,1,1,-1]
def t6946 := AffineClosure.positive t6945 l6945
def l6946 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,1,-1,1,1]
def t6947 := AffineClosure.positive t6946 l6946
def l6947 : Linear 13 := ![1,1,1,1,-1,-1,1,1,-1,-1,1,-1,1]
def t6948 := AffineClosure.positive t6947 l6947
def t6949 := AffineClosure.negative t6947 l6947
def t6950 := AffineClosure.negative t6946 l6946
def l6950 : Linear 13 := ![-1,1,1,1,-1,1,1,1,-1,1,-1,-1,-1]
def t6951 := AffineClosure.positive t6950 l6950
def l6951 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,-1,1]
def t6952 := AffineClosure.positive t6951 l6951
def t6953 := AffineClosure.negative t6951 l6951
def t6954 := AffineClosure.negative t6950 l6950
def t6955 := AffineClosure.negative t6945 l6945
def t6956 := AffineClosure.negative t6944 l6944
def t6957 := AffineClosure.negative t6931 l6931
def l6957 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,1,-1,1,-1]
def t6958 := AffineClosure.positive t6957 l6957
def t6959 := AffineClosure.negative t6957 l6957
def l6959 : Linear 13 := ![1,1,1,1,-1,-1,1,-1,1,-1,1,1,-1]
def t6960 := AffineClosure.positive t6959 l6959
def t6961 := AffineClosure.negative t6959 l6959
end W113Vega13.C00

namespace W113Vega13.C00.N6844
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6844
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6844.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 7 → CachedRows.Data := ![⟨2,0x199f7f60,0x110101001112,[.raw 2 0x35ddf57 6 0x13402012d02]⟩,⟨2,0xe0bc009,0x1011010001211,[.raw 2 0x1d77f75 8 0x135020131020604]⟩,⟨2,0x717923b,0x120101010001,[.raw 2 0x37dddfd 8 0x132020133020904]⟩,⟨2,0x1330f57,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x3bd6595,0x1020010101110,[.raw 2 0x1ff7757 8 0x133020132020904]⟩,⟨2,0x2b5185a,0x1021010101110,[.raw 2 0x1f77757 8 0x133020904013202]⟩,⟨2,0x5326b15,0x1001010121110,[.raw 2 0x1f77757 12 0x133012e012b020908013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6844.length) := [(0x2b014,0,0),(0x55fb7,0,1),(0x56032,0,2),(0x5607c,0,3),(0x55af2,0,4),(0x55ff7,0,5),(0x55e85,0,6),(0x55d2b,0,7),(0x557ef,0,8),(0x56009,0,9),(0x55e4f,0,10),(0x560b5,0,11),(0x56252,0,12),(0x2af26,1,1),(0x55a8b,1,2),(0x55d16,1,3),(0x5603c,1,4),(0x55dad,1,5),(0x7f3b4336,1,6),(0x55faa,1,7),(0x55daf,1,8),(0x560c6,1,9),(0x55ca0,1,10),(0x55b58,1,11),(0x55e6f,1,12),(0x83d22845,1,14),(0x6127591,1,47),(0x2ad2c,2,2),(0x561fa,2,3),(0x55ef4,2,4),(0x5628c,2,5),(0x561d4,2,6),(0x55d1f,2,7),(0x55d09,2,8),(0x55ff2,2,9),(0x55c37,2,10),(0x55e15,2,11),(0x55cca,2,12),(0x2ab7e,3,3),(0x55bfa,3,4),(0x568ce,3,5),(0xdbc0d62e,3,6),(0x5603f,3,7),(0x5557c,3,8),(0x55ea3,3,9),(0x55543,3,10),(0x55d19,3,11),(0x566da,3,12),(0x6268c1b4,3,14),(0x999c05ba,3,17),(0x1de449cec,3,47),(0x1d6ed2b7,3,49),(0xc0c241fe,3,50),(0x2ac7a,4,4),(0x56313,4,5),(0x55e2d,4,6),(0x55fd1,4,7),(0x55db1,4,8),(0x564a5,4,9),(0x55ee3,4,10),(0x55d1f,4,11),(0x55bf2,4,12),(0x2a7a2,5,5),(0x55c5d,5,6),(0x5554a,5,7),(0x569ab,5,8),(0x553d4,5,9),(0x565c7,5,10),(0x5660f,5,11),(0x55501,5,12),(0x2aac8,6,6),(0x56035,6,7),(0x56094,6,8),(0x55f3e,6,9),(0x55be2,6,10),(0x55c92,6,11),(0x55ef0,6,12),(0xa143bb4b,6,29),(0x47d09002,6,34),(0x11291c254,6,36),(0x14ac92a,6,39),(0x8a4e59af,6,54),(0x2adfb,7,7),(0x56121,7,8),(0x55c75,7,9),(0x563c0,7,10),(0x56298,7,11),(0x55bff,7,12),(0x2adf8,8,8),(0x562ed,8,9),(0x556a9,8,10),(0x5596f,8,11),(0x561f0,8,12),(0x2a94d,9,9),(0x5608e,9,10),(0x55ae6,9,11),(0x55eca,9,12),(0x2ab69,10,10),(0x55b32,10,11),(0x56683,10,12),(0x5451223,10,48),(0x2ac20,11,11),(0x56217,11,12),(0x2ac55,12,12),(0x2dacf2c6,12,48),(0x164d5fea,14,35),(0x3fe98663,14,36),(0x2988610,14,39),(0x2c94067c,17,36),(0x5fbf64,17,39),(0x3420c47,17,43),(0xdf297b4,17,44),(0x78d8431,17,54),(0xcc9dcf8,18,46),(0x9dd0d19,21,54),(0x3fa2a5c,23,54),(0x2c144975,24,36),(0xab30c5,24,39),(0xd5cfed5,24,44),(0x6a86e7c,24,49),(0x2a3876d,24,52),(0xd56c81,24,54),(0x2e5d791d,25,35),(0x1de3a8c8,25,54),(0x1dd723a6,26,54),(0x9ea4167,27,54),(0x652f0b5,29,46),(0x2cbe954f,29,48),(0x1a46bf9f,29,49),(0x155634eb,31,54),(0x60997e0c,32,36),(0x2bf9fb,32,39),(0x15af11b2,32,43),(0x3271b2b,32,44),(0x8dd5243,32,48),(0x13189ca0,32,49),(0x5f2b18,33,49),(0xa07e00,35,39),(0x6f07b0c9,35,45),(0x215c2e79,35,46),(0x11b0e6d6,35,47),(0xdb19074,35,48),(0x7e87655,36,47),(0x23f86d0,39,47),(0x21635a7,39,49),(0x106ffa8a,43,49),(0x7aabbb9b,43,54),(0x5847a0dd,44,45),(0xd153804,44,47),(0x48287824,44,50),(0x155542a8,44,53),(0x27abc6c8,46,49),(0x63b28d27,47,52),(0xe91e363,47,54),(0x71347f1,48,50),(0x1e5c4f07,48,51),(0x3393e2bc,48,53),(0x432908f3,49,51),(0x1d8e328f,52,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0xefe41,![9,-13,-6,40,12,-34,1,-17,12,-22,28,24,-17]),(0xbcc06,![1,31,40,14,-9,-10,-10,-33,14,15,-6,6,-17]),(20524,![8,-4,-3,9,24,-33,5,-4,27,-40,6,-3,-11]),(0xd04b0,![6,13,23,33,-7,-40,-24,-24,26,19,10,28,-16]),(0xab7c3,![31,-21,2,34,-12,18,-20,4,-40,-15,13,16,4]),(0x58fe8,![8,-12,-40,15,-6,0,30,7,6,24,20,2,-31]),(0x6af83,![29,23,-17,-29,-12,-36,-16,27,-28,40,3,0,28]),(0xf1ca0,![20,-6,23,40,-5,-16,-9,-26,0,-8,-7,26,24]),(0x4de65,![11,-19,-29,-21,33,-8,7,7,-16,-4,-32,10,40]),(0x51f1d,![18,-16,-5,17,14,-4,-14,15,11,-40,8,-33,-5]),(0x9b334,![23,19,10,-33,0,-40,-24,3,9,2,4,4,-5]),(70629,![2,16,5,-34,10,8,11,-2,5,-16,-3,-40,9]),(0xfc2827,![3,2,4,0,-3,1,-2,-2,0,3,0,-1,-1]),(0x4cfd9,![17,-17,-22,-21,-12,28,-34,40,-30,35,-17,-13,15])]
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
theorem conclusion : AffineWireTree.Solves t6844 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6844

namespace W113Vega13.C00.N6845
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6845
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6845.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0xa2ce03e,0x120101010001,[.raw 2 0x37dddfd 8 0x132020133020904]⟩,⟨2,0x8767f2,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,0x16fb0e4,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x32761d8,0x1011011001211,[.raw 2 0x1d75f75 8 0x135020604013102]⟩,⟨2,0x87f52f4,0x110101001112,[.raw 2 0x35ddf57 6 0x13402012d02]⟩,⟨2,0x9830192,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x540d2c3,0x10120101100,[.raw 2 0x3ddf75f 8 0x12f02012e020b04]⟩,⟨2,0x17cffaf,0x1011010001211,[.raw 2 0x1d77f75 8 0x135020131020604]⟩,⟨2,0x314f7c5,0x1021010101110,[.raw 2 0x1f77757 8 0x133020904013202]⟩,⟨2,0x2ed62bf,0x1001010121110,[.raw 2 0x1f77757 12 0x133012e012b020908013202]⟩,⟨2,0x97d6ce7,0x110010000112,[.raw 2 0x35f7fd7 8 0x130020136020c04]⟩,⟨2,0xddece,0x1020010101110,[.raw 2 0x1ff7757 8 0x133020132020904]⟩,⟨2,0x376186e,0x1010010201110,[.raw 2 0x1df7f57 28 0x133024b367331322c012a01280a1d061c061b10191a120a0e01b417]⟩,⟨2,0x8b8975,0x1101021010011,[.raw 2 0x177ddf5 8 0x12e020b04012f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6845.length) := [(0xd5b84,0,0),(0x1ac267,0,1),(0x1abd5e,0,2),(0x1ab71d,0,3),(0x1abb6e,0,4),(0x1ab45a,0,5),(0x1abc72,0,6),(0x1abbfe,0,7),(0x1ac126,0,8),(0x1abb4a,0,9),(0x1abad0,0,10),(0x1abc6d,0,11),(0x1ac228,0,12),(0xd5dbd,1,1),(0x1abc11,1,2),(0x1abbf9,1,3),(0x1abaaa,1,4),(0x1ac0b6,1,5),(0x1abc0d,1,6),(0x1abbe3,1,7),(0x1aaf78,1,8),(0x1abc41,1,9),(0x1ab9c7,1,10),(0x1aba94,1,11),(0x1abb39,1,12),(0x1be431e7,1,14),(0x19645954,1,17),(0x170c7036,1,24),(0x5d071ce,1,51),(0xd60be,2,2),(0x1abd68,2,3),(0x1abb5f,2,4),(0x1ac079,2,5),(0x1ab981,2,6),(0x1ab799,2,7),(0x1ab3f1,2,8),(0x1ab8c6,2,9),(0x1ab997,2,10),(0x1abeaa,2,11),(0x1ab9ab,2,12),(0x4ee0ab8,2,39),(0x1b7d533f,2,48),(0xd5be8,3,3),(0x1abb8d,3,4),(0x1ab677,3,5),(0x1abbce,3,6),(0x1ab91b,3,7),(0x1ac2d7,3,8),(0x1ab8cf,3,9),(0x1abcb3,3,10),(0x1ac087,3,11),(0xbe6d8ec6,3,12),(0x412f8b15,3,17),(0x9f5d5c4,3,21),(0x6dc3c51,3,24),(0x2dfea71b,3,32),(0x338e9999,3,45),(0x14b37d5b7,3,50),(0xaf061394,3,53),(0x5a4417a,3,54),(0xd5e20,4,4),(0x1aba1c,4,5),(0x1abbce,4,6),(0x1abb0a,4,7),(0x1abd9a,4,8),(0x1abb6f,4,9),(0x1abb31,4,10),(0x1abb92,4,11),(0x1ab9ea,4,12),(0xd5a9d,5,5),(0x1abbcd,5,6),(0x1abaf0,5,7),(0x1ac34e,5,8),(0x1ab6fd,5,9),(0x1abd3b,5,10),(0x1abeca,5,11),(0x1aba96,5,12),(0xd5e64,6,6),(0x1abb95,6,7),(0x1ab8e3,6,8),(0x1abe2b,6,9),(0x1aba50,6,10),(0x1abaf9,6,11),(0x1abeb9,6,12),(0x30c77ed5,6,29),(0x2434e808,6,44),(0xd5f7b,7,7),(0x1aba05,7,8),(0x1abc6a,7,9),(0x1abc29,7,10),(0x1ab908,7,11),(0x1abf66,7,12),(0xd5be5,8,8),(0x1abeba,8,9),(0x1abbc8,8,10),(0x1ab98b,8,11),(0x1ab70f,8,12),(0xd5ec8,9,9),(0x1abc2a,9,10),(0x1abbc5,9,11),(0x1abb08,9,12),(0x401e74a0,9,36),(0xd5db2,10,10),(0x1aba25,10,11),(0x1abd19,10,12),(0xd5d67,11,11),(0x1ab7b0,11,12),(0xd5ade,12,12),(0x3b9803c9,12,43),(0x18f2a0eb,17,44),(6815,17,48),(0x4c43199,18,46),(0x2efe5b,21,39),(0x671fca5,21,48),(0x4e291c1,22,46),(0x1ce2fd7,24,25),(0x1fa7eeba,24,36),(0x50327eb,25,46),(0x36a7801,25,51),(0xdafdcf,29,43),(0xf1cb1ab,29,46),(0x6f32bc6,29,47),(0xcab4c45,29,48),(0x5fd4aff,29,49),(0x120b4dfd,29,50),(0x64dbb155,32,36),(0xbb80679,32,48),(0xcebcde4,33,48),(0x4939e6de,34,46),(0xf339a34,35,45),(0x439556f5,35,46),(0x6850078b,35,49),(0x1008af35,36,46),(0x2063c388,36,51),(0x4081aa1b,36,53),(0xeaef10,39,47),(0x2b1d2ed,39,49),(0x37307b0,39,51),(0x1028ea7,39,52),(0x56c53cd,39,53),(0x26130ed,39,54),(0xa5ddf4f,43,49),(0x1d6aaf3d,43,51),(0x1ef16e1,44,46),(0x18d64de,44,53),(0x2265942d,46,48),(0x2a54641f,46,50),(0x2e88b574,46,51),(0xc9e37a,48,49),(0x4b7dcdb4,48,51),(0x64d72515,48,53),(0xd2d3653,48,54),(0xf24c3b9,49,49),(0x1cb913c9,49,52),(0x1a2643b5,51,52),(0x33125913,51,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x34669,![24,21,32,-3,-8,-1,-4,-38,-23,-5,-17,40,40]),(10264,![31,-35,-13,11,-3,40,-5,3,-39,4,-10,-5,-6]),(0x9dd84,![22,-4,1,-20,6,-18,6,-8,-7,-16,15,21,-40]),(42411,![5,-6,-1,7,20,13,-16,-32,-29,5,-16,35,40]),(0xf9c42,![31,-31,-24,40,7,33,-7,7,-30,16,3,-34,-20]),(33606,![13,-31,-40,8,23,-31,20,-19,35,2,15,18,-4]),(0xbbfdc,![40,5,8,-21,19,-21,-23,2,-19,-33,9,3,-20]),(0x15e38a,![28,30,-32,-25,4,-30,31,28,-26,35,-10,-23,40]),(0x291a8,![6,-31,-40,13,-1,5,-5,22,24,14,10,-34,-3]),(0x7cccd,![14,-26,1,18,15,40,-19,-4,-38,-9,-28,-6,37]),(0x4f80c,![7,-24,-7,21,31,-10,-6,-40,18,17,-11,30,-19])]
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
theorem conclusion : AffineWireTree.Solves t6845 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6845

namespace W113Vega13.C00.N6846
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6846
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6846.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x2ff5870f830e01c,0x1210010000111,[.raw 2 0x1df7fd5 12 0x130020c0401350209020306]⟩,⟨2,0x234793a9be5cfb2,0x110020000111,[.raw 2 0x35fffd5 16 0x130020135012f012e020c020902030c]⟩,⟨2,0x1cf7a9bea5bd686,0x210010001111,[.raw 2 0x3df7f55 12 0x1300203040135020c020906]⟩,⟨2,0x1f80a546604fe98,0x110101001112,[.raw 2 0x35ddf57 6 0x13402012d02]⟩,⟨2,0x74137685531a96,0x120101010001,[.raw 2 0x37dddfd 8 0x132020133020904]⟩,⟨2,0x3f5e3fbdb287f04,0x110101020001,[.raw 2 0x35ddffd 12 0x132020133012e012b020908]⟩,⟨2,0xfac090141f2102,0x110101021001,[.raw 2 0x35ddf7d 14 0x13202030401330131012e020908]⟩,⟨2,0x1c71d2d7316d1e8,0x101101210001,[.raw 2 0x375ddfd 12 0x1350134012d020908013302]⟩,⟨2,0x3d6bbb771a6ff7c,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x46301d6079a9034,0x1021010101110,[.raw 2 0x1f77757 8 0x133020904013202]⟩,⟨2,0x15630f0a17ff486,0x1011010200111,[.raw 2 0x1d77fd5 30 0x37313730372d012a201d0a1a3616361516140a0f6e0c028e170135020304]⟩,⟨2,0x2f158fac88a8c36,0x1000120111100,[.raw 2 0x1fdf55f 12 0x12f012e012b020c08012c02]⟩,⟨2,0x67c95db05f82c,0x1010010201110,[.raw 2 0x1df7f57 12 0x1330201350134012d020908]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6846.length) := [(0x2541de26c36c254e,0,51),(0xf8b51b2ed623e00,1,24),(0x55c4ad7e826aedc,2,39),(0x5766f57cd4931de,2,44),(0x50e05b4401eb504c,2,53),(0x18ac4581648c2aa4,3,14),(0x1226a0628cbc6b88,3,17),(0x337367399888880,3,18),(0x19baf0449e8dd180,3,24),(0x1b3ccbaf37a316b4,3,33),(0x14ed74e310af9fbe,3,45),(0x27ac89838473f9b4,3,48),(0x77467d3213445afe,3,50),(0x5ee528094f7325c,9,20),(0x70cd7370beb9326,9,47),(0xbaad7bb39170d4a,12,43),(0x560cb9223f7a8122,12,46),(0x3810f770724902fa,12,48),(0xc20a48e0915580,13,22),(0x5ef3318e9168684,13,52),(0xef8c7ccb71c1c74,14,36),(0x55583efe5053d64,14,48),(0x9363bbe3696f18,14,52),(0x1fe8bb122125bf6,19,51),(0xccbb4c70cdbad4,20,24),(0x1816e531ef7e056,20,46),(0x6fd2c01e059aa8,20,48),(0x2279e1818092630,21,29),(0x1b4c99c48bf680,21,46),(0x5b79356611130e,22,38),(0x3503d940cb42978,22,44),(0x76050e0a12bb27e,22,51),(0x207b93bf0c349a0,24,25),(0x8370fda1730edb0,24,36),(0x19bfb5dddb228,24,39),(0x2e829f8d3597622,24,47),(0x1113281402edf9c4,24,51),(0xb665063c448a762,24,52),(0xb673872e024bb7c,24,53),(0x60cd913ce4240a0,26,45),(0x2612a8e1bb419c8,26,46),(0x2242a2ad10287a2,26,51),(0x14b52c2510421a,27,51),(0x15d7a5f13bc48dc,29,29),(0x3746b108115f1ca,29,46),(0x3939b602683b50e,29,47),(0x37a5220d72db21c,29,48),(0x3d300d5b914e662,29,49),(0x6eab22296b994be,29,52),(0x98c8c4ed46a3e6c,29,53),(0x24da9b79a703b54,31,48),(0x3de4fa866e8f05e,31,51),(0x27c42a7c9b7a3108,32,36),(0x5334df36ef39fc,33,44),(0x77754db6b58351c,33,53),(0x1d0a8c35b287cee,35,45),(0x22fd059acfc49b2e,36,51),(0x51a86c93a43409,41,46),(0x85350add9ee7fa,42,46),(0x351f3512512e99,42,51),(0x76dc97f6df889e8,43,43),(0x19155f86144d8ac3,43,45),(0x58e2432a075f735,45,45),(0x806cdcb75da4c6b,45,46),(0x1046a05772dfed2b,46,46),(0x144e903ba7606cfd,46,48),(0x3b6d611fe6771b3,46,49),(0x67aa7cd5ced380f,46,50),(0x1259fe829bacd56d,48,48),(0x1b269a934aca2f79,48,50),(0x9eb2f7cbb2f9f98,48,51),(0xa059d26a23cce43,48,52),(0x40f52f05739b2cf,49,51),(0xb6b38b386fa584b,50,50),(0x118c7a828b8ee268,51,52)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x2fa1eabd2125220,![1,0,0,0,-2,4,1,-2,-4,2,-1,2,0]),(0xfd483f2ba090,![10,2,-2,0,-18,37,7,-15,-40,15,-11,17,-1]),(0x3bdf47c1a263e04,![2,-3,-4,0,0,0,2,1,-1,-1,3,-1,-4])]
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
theorem conclusion : AffineWireTree.Solves t6846 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6846

namespace W113Vega13.C00.N6848
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6848
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6848.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x6e06fc2d19066e6dc,0x120101010001,[.raw 2 0x37dddfd 23 0x13202053505340533021d021602150214021114030f13]⟩,⟨2,0x2429d2f065f16a424,0x110101021111,[.raw 2 0x35ddf55 20 0x12a01290128012701265a21141a01af0f013402]⟩,⟨2,0x4cdd546458809ec98,0x110121001111,[.raw 2 0x35ddf55 22 0x12a01290128012701261421461f141a01af11013402]⟩,⟨2,0x162e5cd0c3ea420c3,0x1001010121100,[.raw 2 0x1f7775f 25 0x13402030202060535053305320a240221041d021902120f11]⟩,⟨2,0xef9eb56d50e18c2e,0x110121000111,[.raw 2 0x35ddfd5 26 0x37353732052a1c21321f061b1c191618060f01c3130134020304]⟩,⟨2,0x5e91994bac8936386,0x1021010101110,[.raw 2 0x1f77757 23 0x53505340533021d021602150214021114030f13013202]⟩,⟨2,0x355e6b6d972fc2d36,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x215d3ce0a2fe77fa6,0x110021000111,[.raw 2 0x35fdfd5 23 0x1300206040f340a24021f021d02180214021214030f11]⟩,⟨2,0x3a17ba3d55fbf85f0,0x1201101111001,[.raw 2 0x1f5d57d 22 0x12a01290128012701261421141a461201af11013502]⟩,⟨2,0x17e1c4809a0280005,0x1001010120100,[.raw 2 0x1f777df 25 0x1340202040535053305320a240221041d021902121e030f13]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6848.length) := [(0x87cde9de1885c3d2e4,0,35),(0x12c175453d01bbebfe,0,46),(0x4041354142b68a274e,0,52),(0x49f1792967eca0a33e,0,53),(0x1a1fe0c02375dc410,2,25),(0x1d77e14962551cdadc,2,35),(0x4c41507cdf06aeb6,2,39),(0x592a849689c84c4578,2,51),(0x3a5545961b8066c14e,2,53),(0x330a186336a665d3d6,3,12),(0x10e5f9c8467414cdaa,3,14),(0xbb531e6b0719242f8,3,18),(0x183ff1388f065c5528,3,22),(0x569ffde79e2015fe10,3,36),(0x8d3174333e0a06d98,3,47),(0x370406916c80ea852,3,48),(0x28cd09d2d249cd756a,3,49),(0xc2f556f52f89b65194,3,50),(0x16696e306e7b1ad1c,6,20),(0x21935a33a189bad278,6,27),(0x2978cc20fca185a0fc,6,29),(0x2f44e7b2569c2c23f0,6,36),(0x1ced94e1947f2ef63c,9,49),(0x8fd42d1d39484718c,12,22),(0x1e0439cca458eb1ae8,12,26),(0x11d7536c8e0ed496b8,12,33),(0xdf67129c8fdafb58,14,18),(0x5d15acd54b2915b44,14,19),(0x749a9e83727666f0,14,22),(0x404e6f7d3eba1b10,14,31),(0x8c1313a1047a1718,14,33),(0x7e3190baaf5dd91bc,17,18),(0x4208d0b5d7e386cf8,17,22),(0x1801ddc943d94275c,17,25),(0x2aa56e40e3071d7900,17,36),(0xe8ff6ce400331882,17,39),(0x75776133623b23c02,17,43),(0x16a80c4dcdaf454bc,17,51),(0xf46d8c56a72f7bf68,17,53),(0xaf1a36beeab53ef24,18,22),(0x832a0234eb16d9244,18,32),(0x8b5adbd95b41d8308,18,33),(0xbbce5d258d60694ce,18,46),(0x7593bac11f67b60ec,18,52),(0x83db2627f7467b32,20,39),(0x5015fde794b98f676,20,47),(0xd7a99994ffc5722c,21,29),(0xa4c37863dc6c2fae,22,39),(0x59d57ea08ae3eeb58,22,51),(0x7d469d0589a89dac4,22,53),(0x47db524953ab49e40,24,35),(0x62b5b94f882cb17cb,24,43),(0x5015fde794b98f676,24,47),(0xf5c2c9dca3e5ec6b,24,49),(0x26fb794ea56c2e0da,24,52),(0xa810cfac2ed73658,27,29),(0xef7faf01bb3513c,27,39),(0x3720e6bdac96b9b88,29,29),(0x7240c2ac10b16fe,29,42),(0x66350d90bef533ac,29,47),(0x942e0430fb6d50dc4,29,49),(0x9e12374d7027e5c,29,50),(0x59ae26c632ac2d2c,31,39),(0x138cc2dfcd0a045aa0,31,50),(0x17eacb78a5eb8e6d72,31,53),(0x224bddb274cb4ed318,32,36),(0x49149ad73b5a1446e,33,50),(0x14b5cc2c38400c645e,33,53),(0x882aac96d3022d250,36,46)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x10a7ae18376f75740,![2,-1,-1,0,0,0,1,0,-3,4,-1,1,0]),(0xd726370530e0eed4,![3,1,2,0,-2,4,1,-4,-2,-3,1,1,4]),(0x2a7272b48cafcfbe8,![1,0,-1,-4,1,1,-1,-1,-1,2,0,-1,1]),(0x99192301dc5b3ac,![2,12,5,-37,25,-30,26,-33,34,-40,12,26,-30])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 4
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
theorem conclusion : AffineWireTree.Solves t6848 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6848

namespace W113Vega13.C00.N6849
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6849
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6849.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x504ff197361ad988c,0x110020000111,[.raw 2 0x35fffd5 25 0x1300214340a2e01270a2404210420021d02180a1714032315]⟩,⟨2,0x1c5b0edd507254d4c,0x110101021111,[.raw 2 0x35ddf55 20 0x12a01290128012701265a21141a01af0f013402]⟩,⟨2,0x1f6e09acccf22079c,0x110121001111,[.raw 2 0x35ddf55 22 0x12a01290128012701261421461f141a01af11013402]⟩,⟨2,0x78e3f058b33ff4280,0x120101010001,[.raw 2 0x37dddfd 8 0x132020133020904]⟩,⟨2,0x83da0de52adc8994,0x110021000111,[.raw 2 0x35fdfd5 23 0x1300206040f340a24021f021d02180214021214030f11]⟩,⟨2,0xb0b634a058fe27b0,0x1001101111002,[.raw 2 0x1f5d57f 6 0x13502013002]⟩,⟨2,0x46a016898215e0e60,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x3bc9188a1d64754e8,0x1021010101110,[.raw 2 0x1f77757 8 0x133020904013202]⟩,⟨2,0x26f773965e1743fc6,0x1001010120100,[.raw 2 0x1f777df 12 0x13402020401320203020106]⟩,⟨2,0xa9ae302f3f7081e6,0x1001010121100,[.raw 2 0x1f7775f 12 0x13402030202060132020104]⟩,⟨2,0x34a30ad84179897d4,0x1001020111000,[.raw 2 0x1f7f57f 42 0x13402030401e13201e13102c53001e12f05a32e242a042601c82401b421028e1f5a1e5a1b320f0d8b1b]⟩,⟨2,0xb6df362d60138784,0x1001120111000,[.raw 2 0x1f5f57f 23 0xf340a24021f021d02180214021214030f110130020604]⟩,⟨2,0x360c67beef8a0bf8,0x1020010101110,[.raw 2 0x1ff7757 8 0x133020132020904]⟩,⟨2,0x2855adc316ed22aac,0x1010010201110,[.raw 2 0x1df7f57 10 0x1330201350131012c06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6849.length) := [(0x1e55779d8063e6dc5c,0,52),(0x818601217919da92d0,1,12),(0x477ccf5ad0756a408,2,35),(0x6c9a6f819e22791b8,2,39),(0x1c11314d0ba9929b94,2,51),(0x9f067729233a15a998,3,12),(0x1929f34b53db338d98,3,18),(0x2ab46e8848364bd0f8,3,22),(0x418068aeda272ab4,3,42),(0x254594e57cdbdfe16,3,45),(0x75109d6c5f8ba3f64,3,47),(0x32c663b1e2ebc8e722,3,48),(0xc1a26705d228447db8,3,50),(0x8527917c5076fc3ce,3,51),(0x114aac7772167b1d0,6,20),(0xad0f7868debc7dbe8,6,31),(0x9be1d2f5d999fe3d0,6,36),(0x2b2cc6d1fbd85b9acc,6,53),(0x1b1415e845338e3000,9,35),(0x3c523602255a6a1260,9,36),(0xe23085bfeb7e4cb90,12,26),(0x4d145c5f169b2f840,12,43),(0x76ea50e10db5e2c24,12,46),(0x3bdfded3d9b5ffa9bc,12,48),(0x1b09e077b5b72aeb0,14,18),(0x4559aff28b7090df0,14,19),(0x42cd183b194d58bc,14,39),(0x12116c3f70dc8054b4,14,48),(0x493152c02f018ead0,17,18),(0x183c1eb612c1daa898,17,36),(0x8bcc39cc50f91f08,18,22),(0x60061206e6802e910,18,33),(0xff6ad8e6295fd484,20,39),(0x2c5b2c6b1d683e90,21,36),(0x85522417bbc931568,22,35),(0xefd45c0bedf1730,22,39),(0x62707a409a51a2b24,22,43),(0x29045936411e3a4a0,24,35),(0xcf8229a0468b46a94,24,52),(0x51afed97e0d2c73b4,25,53),(0x1f5ef93c652cfcf10,29,29),(0x5e3514d5b88d3d658,29,46),(0x45f0af32eeee6bc24,29,49),(0x5e3514d5b88d3d658,29,50),(0x2d97e1b0e7b80daf8,31,32),(0x29cba6419586a9544,31,47),(0x1198dd6283c69ea28,31,50),(0xdd41d4631ced20c4,31,51),(0xa3440fa051fb7f028,31,52),(0x19b6657a7ac3508848,33,36),(0x2a3a9226d837324c,33,39),(0x464287c5b5171d84c,33,49),(0xfcf005eb788e84dce,35,43),(0x3901a2a0741ea04424,35,48),(0x1749ba7470ad94fca2,35,49),(0x294655f600ae54a8fc,35,53),(0x273c24e250fd061c70,36,47),(0x1a10d1e3d45595920,36,53),(0xaac2c2cac29cb2b6,39,53),(0xdee9b85a73c8594c1,43,43),(0x4418c7a997f17f63c,43,48),(0x773157db7d9890c67,43,49),(0x1671abb83bd9033a8,43,52),(0xcc37d1fbb20ef2142,47,53),(0x196857c0871993b4a,48,48),(0x11f03fbba469510ac6,49,52),(0x107db636a6047fbf1e,51,53),(0x45f8f505d61308ca46,52,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x8820afe736704a60,![2,-1,0,0,-3,4,-1,1,-1,2,-1,-1,-1]),(0x11e4532231297e458,![1,-1,-1,-1,2,3,0,-4,2,0,-1,0,-2]),(0x6192b0220596980,![12,11,-3,-2,40,-30,22,-36,21,-32,11,8,-9])]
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
theorem conclusion : AffineWireTree.Solves t6849 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6849

namespace W113Vega13.C00.N6853
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6853
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6853.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0xbae941877f8537ce9fd123f4c,0x101201010011,[.raw 2 0x377ddf5 10 0x133020104012f020c04]⟩,⟨2,0xdb453842c027bfc721f428afa,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x31ebb07862b2f6a5f50172fd58,0x100101011002,[.raw 2 0x37ddd7f 28 0x1360237313730372d012a201d0a1a3616361516140a0f6e0c028e17]⟩,⟨2,0x1862aa190b1c9d113234ac7fb0,0x100100121100,[.raw 2 0x37df75f 8 0x12b02012e020a04]⟩,⟨2,0x819cd0b5800298b0f24022a0a,0x1010210101100,[.raw 2 0x1df775f 10 0x12f020c040133020104]⟩,⟨2,0x65e877986966c3964e4e9209c,0x1010010101112,[.raw 2 0x1df7757 8 0x134022204013302]⟩,⟨2,0x3788405969bbe6b21eb3cd1ba,0x10210101100,[.raw 2 0x3df775f 10 0x12f020133020c020106]⟩,⟨2,0x3ed702c27804f5170174995e,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,0xbfc5241938c638f7bbf4643f8,0x1011011020011,[.raw 2 0x1d75ff5 8 0x12e020a04012b02]⟩,⟨2,0x11b155851919ff94d3da78d762,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x9829c1e58e1dfe4e116153534,0x1101021010011,[.raw 2 0x177ddf5 31 0x53614350f331930322e0a2d192b02271423021d061a02130e0d461b012f02]⟩,⟨2,0x8cd62fe5514c5e8602ca80fac,0x111021000011,[.raw 2 0x357dff5 12 0x12c02012f012e012b020c08]⟩,⟨2,0x38b9e9e3d0a2760ae0f7cc3ae,0x1000120111100,[.raw 2 0x1fdf55f 12 0x12f012e012b020c08012c02]⟩,⟨2,0x84d2ddff555249d814fcd8d9e,0x1011011001211,[.raw 2 0x1d75f75 8 0x134020904013102]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6853.length) := [(0x711a27e0e4177cc49ae095b310,1,17),(0x9c1494541bff2a447e64c6bd70,3,20),(0x11bb67d995f5945c3e65e5cc8e4,3,53),(0x99cc3003b65f7d69bcdc87276c,3,54),(0xc61352dbb2a2fcc292229caf28,12,46),(0xa8ea97ed4fbcef25752f5cdce2,12,48),(0x4142d66813ca03ee7a55591b60,12,54),(0x17a77829363bae61948bd9338c,13,46),(0x2de1f95637b48ca1f2ef98fc18,13,48),(0x4434246c72655edc56bd5ca424,13,54),(0x167ab7b0821cfe46c208e0c2a4,14,29),(0x1ddff50b9b1ad93c757b066444,14,35),(0x2b836456b7b4adc1ee441b4658,14,46),(0x1502a0396aeaed362b8b074c18,14,48),(0x1fa2253e8e24d1aa684a228358,16,48),(0x29c03f9875dcee7e866112bf60,17,35),(0xad2ef4cee34bccd5e1d3d3df2,17,49),(0x295dc085bf3235748c7db6c746,18,46),(0x7e2e1d6ff3af95f3b1e355018,19,46),(0x90d5d891969b5007fc0c62704,20,24),(0xbdd909d1324ebee997b7cea50,20,48),(0x683d05ffad8d734e260db32a10,21,35),(0x4dead05ffa9afb04b799bb1b2,21,46),(0x33ca45e460498282adacbb717e,21,49),(0x1f54e6567dbb22c1f61e315e9c,22,32),(0x75b3f6d4288a9d06cddfa28e94,22,35),(0xb7e51ebd5c28e9ceb7606e333a,22,46),(0x4cec27506a9dae80a474f4a442,22,48),(0xac51a7004b88ace642d5bd6f8,22,49),(0x18b46e90d11ba14354f7bd367c,22,54),(0x51bc8cec848f3d0466179d398,24,25),(0x47e744c7eb05c5c2a6f25d860,24,34),(0x102118c7266901980c36ae77a,24,39),(0x25b6ec92a0331c5bf7836d2,24,45),(0x1dd017f991801acb2d1da92ee6,24,53),(0x2ab71bb661fdda453491fbcd38,24,54),(0x30c927cc4ba6081d1751cec584,25,29),(0x49de1f49998b0c281bafef868,25,32),(0xc8715934026c58e18e2b9c278,29,30),(0x91821bc13d90a804b901e4124,29,32),(0x1de5080bec7cae5a9ba688f47c,29,33),(0x4820e0f3237246fb5c0905dee,29,39),(0x1bd6d83489b5ad2619d848e4ce,29,44),(0x3129861221b3707cfc19903a4c,29,46),(0x243164cba060045ddcf4668d2,29,49),(0x18dca00e51a6c390c75b09622c,29,51),(0x4ae358a4ab5372cfa5808fbc08,29,54),(0x5ad721471de79ebfa6d013dca4,32,36),(0x1baca1f813d872582b51c2544e,32,48),(0x77a16d9796fa653ffd066de90,32,49),(0x25c1cca5a1dda20ca0a268a25c,32,54),(0x3344f9bf045e5e4363ec4295d4,33,35),(0x4bf0aff721a16cf35d84c7982,33,48),(0x44f98b49dbe4e7aee6210daab2,33,54),(0xa8ea36e5d0fb524676d1e62dd4,35,49),(0x5ebb776454a823f918db1115f,39,46),(0x20a0efe3e281ca1388a749d9d,39,49),(0x90f7de906547d06640da2c6b1,39,52),(0xb20694bd5f9caffff4574492,40,52),(0x5955d80b3b75a763bf5884dd8,41,46),(0x23f1dc4c709d03ba2fd0f86a2,41,52),(0x7710d1e8b2a460690b9fa08c,42,52),(0x289b3d41ede3f72b818a346320,43,43),(0x6ce9c8811984248b782527ea03,43,53),(0x2ff48857b51f771db5c3bed98a,43,54),(0x38631a3db5215b0acb975a7a43,44,52),(0x8aff08dc7af347b169320755fe,45,46),(0x41d274387b0db66b9e666a04d0,45,52),(0x434d0b95db00dfbaed398046bf,48,52)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x14bd9ad1d2642243d7edf514,![2,2,9,-10,8,16,18,-3,-4,-7,17,-40,-31]),(0xf1cfa8bf18faa10794d65dc04,![1,1,4,-1,-3,0,3,-3,0,2,-3,1,0]),(0x1081ab49291daee18421e990,![7,7,40,-14,-30,3,30,-27,-2,23,-31,8,-5]),(0x1a479e16beb7c4e1ca29e890,![10,10,5,15,4,-14,-28,-9,16,-24,-40,22,40]),(0x1081fa74c917981c740dd38c,![1,1,17,-38,24,13,9,-16,6,-40,4,-17,3]),(0x2925f69836fd3c4348fb59634,![0,0,3,-3,-4,-2,-3,4,0,0,2,-1,1])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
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
theorem conclusion : AffineWireTree.Solves t6853 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6853

namespace W113Vega13.C00.N6855
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6855
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6855.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x6d4cd42626a60b2,0x100100111200,[.raw 2 0x37df57f 10 0x12b0201360134013306]⟩,⟨2,0x224f3b882a448ee,0x200100111100,[.raw 2 0x3fdf55f 10 0x12b0201360135012c06]⟩,⟨2,0x182dd91e7d10a9c,0x10210101100,[.raw 2 0x3df775f 12 0x12f02013601350133020108]⟩,⟨2,0x1f7f3838404b670,0x10120101100,[.raw 2 0x3ddf75f 31 0x12f0205372335193328304b2e0f2d282b03271e23021d081a0413160d6e1b]⟩,⟨2,0x27ed8835b208940,0x1010210101100,[.raw 2 0x1df775f 12 0x1360135012f060133020104]⟩,⟨2,0x153c86ea2fd7fd2,0x102101010001,[.raw 2 0x37dddfd 8 0x133020136020304]⟩,⟨2,0xb83f34c0bd88df6,0x120101010001,[.raw 2 0x37dddfd 8 0x132020136020304]⟩,⟨2,0xc6724e7e164a2a,0x1011011000211,[.raw 2 0x1d75ff5 10 0x1360134013306012b02]⟩,⟨2,0x4fbfcda13154a38,0x1012010101110,[.raw 2 0x1df7757 8 0x136020304013302]⟩,⟨2,0x183478173609a24,0x1211011000011,[.raw 2 0x1d75ff5 10 0x1360135012c06012b02]⟩,⟨2,0x56fe41b9568abac,0x1101021010011,[.raw 2 0x177ddf5 31 0x5372335193328304b2e0f2d282b03271e23021d081a0413160d6e1b012f02]⟩,⟨2,0x3279a8a512aad46,0x1011011020011,[.raw 2 0x1d75ff5 8 0x12e020a04012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6855.length) := [(0x1920805215f2e664,1,14),(0x26cc95a55e914650,1,17),(0x752f45dd4679d58e,3,47),(0x7f096fccfd128a,9,39),(0x25a687a4e488428,13,46),(0x18571e6c4d5dc018,13,48),(0x7317175f2132ccc,13,49),(0x29c9bfc2c6c8021c,13,53),(0x225e50ed302e3d0,13,55),(0x48ad82e31b37614,14,22),(0x1a6234697696ba,14,49),(0x87527478ccf9482,14,55),(0x1ca1eb729499ee0,16,24),(0x3de8d0ca4a2848c,17,22),(0x2d344e3ab088b4c,17,25),(0x112da9d706a3aca8,17,35),(0xbcf0a094f3a688,17,39),(0x8dce7c710f0bf46,17,49),(0x15d2c0be80f82540,17,51),(0xea5900974322618,17,53),(0x25bc0094259b8ca,17,55),(0xa20c887ed83ff46,18,49),(0x1f92a6558f9119e,19,49),(0x3253f102014901e,19,52),(0x616d31e19b82082,19,55),(0x2329a9c517f238c,21,49),(0x8b20bef222a6764,21,55),(0x2f9f52f761cc2ac,22,35),(0x20ba4d40c51ceab6,22,52),(0x38c408677de854,24,39),(0x48ff917f46cfca2,24,45),(0x6f3ee6b4da2b3d0,24,47),(0x13abaa680ca28356,24,53),(0x7ab7393440a8e0a,25,49),(0xeea84fa126359e,25,54),(0x41d8f0423b9ac44,25,55),(0x1f2f9ae379710e58,26,35),(0x422720158892cee,26,46),(0x386a10d9dbaef2,26,49),(0xa3a00e377ddc6b6,26,53),(0x2aa76149c57cb4,28,55),(0x35ae4fbe762f870,29,29),(0x15443be871206b4,29,32),(0x1245ab23e7bed2c,29,39),(0x145df471289a88fa,29,46),(0xcbe1d2f19cd9dbe,29,55),(0x12de22734bcda24,32,35),(0x1517948a748939a,32,48),(0x58993858656f652,32,49),(0x10975edcb6a9e54a,32,50),(0x9a58099b93984d8,32,53),(0x83b360764758282,32,55),(0x519c5a15271953a,33,48),(0xe7b50bdff9fd890,33,49),(0x83c449c5b2e64ba,33,52),(0x4ea43cafd48bd36,33,53),(0x988b133468073d6,33,55),(0x2bc836fc93c78fe8,35,35),(0x77c7053af6fe5298,35,51),(0x526f1942316859b8,35,52),(0xe50a51803501d5,38,48),(0x752ed7f9d1ab6e,38,55),(0x7adfcaf09c7d70,39,51),(0x418a82fb66dee58,39,52),(0x3340432fded30da,39,54),(0x3382d5821cf50,39,55),(0x258800eea7afc65,40,55),(0x757f522785f267c,43,53),(0x538a1b3979ee65,45,45),(0xabcaaeb7c2fcf72,45,46),(0x209ead3784007e1d,45,54),(0x3faeb9cd7f286,46,46),(0x3ea8dec1b35c5356,47,54),(0x364596a956444a0,48,48),(0x7686f8017130cb,48,50),(0x1139f6a43078d46,48,52),(0xdbd43a5a29bc1a1,50,50),(0x160c70256c039f39,51,52),(0x3186aeb2a4f6b743,51,54)]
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
theorem conclusion : AffineWireTree.Solves t6855 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6855

namespace W113Vega13.C00.N6857
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6857
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6857.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x5ab36d6f4d7da538380c,0x120101010001,[.raw 2 0x37dddfd 8 0x132020136020304]⟩,⟨2,0x3bcf6763f81894abe12e,0x110101021100,[.raw 2 0x35ddf5f 8 0x13802012d020104]⟩,⟨2,0x170719da2320b61b5178,0x120101011001,[.raw 2 0x37ddd7d 8 0x132020304013602]⟩,⟨2,0x10460e11cfc6c90236ba,0x100100121100,[.raw 2 0x37df75f 8 0x12b02012e020a04]⟩,⟨2,0xe051e43709cfb0c067a,0x100100111200,[.raw 2 0x37df57f 10 0x12b0201360134013306]⟩,⟨2,0x346a2fe75036fb855f60,0x200100111100,[.raw 2 0x3fdf55f 10 0x12b0201360135012c06]⟩,⟨2,0xc90908d8d83fd22d642,0x1001010120110,[.raw 2 0x1f777d7 12 0x136012e012b060132020304]⟩,⟨2,0x20944977d940b095e454,0x1021010101110,[.raw 2 0x1f77757 8 0x136020304013202]⟩,⟨2,0x10cb6ca3e33fd4c738d0,0x10120101100,[.raw 2 0x3ddf75f 31 0x12f0219350f331930372e0a2d052c1e2b02271423021d061a02130e0d4b1b]⟩,⟨2,0xa021440ccb42a793130,0x1001010120001,[.raw 2 0x1f777fd 8 0x12d020138020104]⟩,⟨2,0x2f44c3a80eab20ebd048,0x1101021010011,[.raw 2 0x177ddf5 31 0x19350f331930372e0a2d052c1e2b02271423021d061a02130e0d4b1b012f02]⟩,⟨2,0x88c13877db89ccd6ca,0x1211011000011,[.raw 2 0x1d75ff5 10 0x1360135012c06012b02]⟩,⟨2,0x12f74f8b0c5206ccc330,0x110120100100,[.raw 2 0x35df7df 15 0x1310130012f01250209012e020304]⟩,⟨2,0x4cb24de0aafa6e6f2c,0x1010011001211,[.raw 2 0x1df5f75 10 0x1340201360133012b06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6857.length) := [(0x165f1afb77174b4c30514,3,14),(0x196c18acd663dc0d7abc,3,16),(0x2a80b0e162935a50089c,3,40),(0x6bd8d173fb8f5c9b016,3,42),(0x69d1ed7c8a8dde2efd32,13,51),(0xbe680aea62a9a02d46a0,13,53),(0x10ceb2b28edbf8d14e10,14,35),(0x3ba6bb6bf419d3529e6,14,39),(0x9400d049befb48194f04,14,48),(0x1792c13012087bf775ac,14,52),(0x31ab81187e9b17fb29a6,16,46),(0x6ed19b97993b2b1f194,17,22),(0x4f94f5c34be6e035c568,17,49),(0x2a4363988ddf84741584,17,51),(0x80e42ab83ef7ee16e97e,17,52),(0x34926119b846b9d64274,18,35),(0x71fc296cc8ac3a307358,18,43),(0x3abd90c8dd057682b4,19,39),(0x64d4b4e8a214f1d8b16e,19,43),(0x1605db5cd49eaa5d8678,19,46),(0x612c48ff5eca8f42e94,19,49),(0x94ff9773f11e6aaf874,20,39),(0x1cda4bf1624a7835a2b0,22,22),(0x1c75f926e6d78a60207a,23,49),(0x43f565f6adf0981508c,24,39),(0x4aee79152b24a2ef35a8,24,47),(0x7fdfb16146084ee5662c,24,53),(0x5fcedb1205c47f671a0,25,25),(0x534d70e92e33736a29b0,25,35),(0x298acba1cdd680d86f8,25,39),(0x1b97104016432e954b4e,25,43),(0x1d6e5bff44c115eb0e7c,25,45),(0xef4acedd83fa62309e1e,25,46),(0x82d4b981ff035c1b5228,25,51),(0x42834afc788a9574130,26,39),(0x606637fda1033cb6db04,26,43),(0x14b4160f516d44ea958e,26,53),(0x67bcb3c41ee6df03436,29,39),(0x8bb390c0a328769be7e,29,44),(0x62473b6e6d42da8b6568,29,46),(0x3ef0dfefc457f0f0123c,29,47),(0x41faa6fad180a06c9dac,29,48),(0x32581c423b9b8424f81c,29,49),(0x5adebacbfd206efddd64,29,51),(0xa488c5498903545cefd2,29,53),(0xb2f5ec2e955d65baa5d8,29,56),(0x68e836f400327beeb838,30,49),(0x9df029307f8b5aec613c,31,35),(0x5d851f942fe9ea11eaf0,32,35),(0x7829bdffd4c6654955d8,32,51),(0x4a3219210b3990455ac,33,39),(0x3726153e16d6aa70e12c2,34,46),(0x4724d7aabf6c2e41c6,35,40),(0xbd3c59d88260a0c9cea8,35,51),(0x172f4eb91c2cbc8442752,36,56),(0xa8a1a0736d944374394,38,49),(0x1709773103374979a3,39,39),(0x478ee7fdce281d5790,39,41),(0x61e395bdc82257e514,39,42),(0x2ae0789cecc4c274a6,39,46),(0x12a9c8070d2f0238cfba,39,54),(0x1547ef332307afb6f88e9,43,48),(0xd700c4511826b7f9ab8,43,51),(0x284a04b319666737af8b9,43,53),(0x188f046d3963dc53a14b,44,44),(0x2a9cfe14bdfcae453cca2,44,46),(0xde71c4e8d4163ca3046a,44,53),(0x1879ac4aec2d63066351d,44,56),(0x285a2fd84c8d30c22745f,46,53),(0x5f1ffe4c7dcc55ed0e4a,47,47),(0x66c2c22f1ce60a6254d5,48,48),(0x243a7b20fd58ff6df47f,48,56),(0x76d925d9a0996783450f,50,56),(0x2bfa20c8c3938975f130f,51,54),(0x71cf2fa01dd6fdb4bd1c,52,52),(0xf6689c7741144d7ff7db,52,55),(0xf427f0d636258f195f27,53,54),(0x1ac1e88affea5a1ae1998,53,56)]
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
theorem conclusion : AffineWireTree.Solves t6857 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6857

namespace W113Vega13.C00.N6858
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6858
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6858.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 24 → CachedRows.Data := ![⟨2,0x1cf8c028412f52af240,0x1211011000011,[.raw 2 0x1d75ff5 10 0x1360135012c06012b02]⟩,⟨2,0x6d9f5ba9e89fa4491a,0x1011011201011,[.raw 2 0x1d75f75 12 0x138020a0206020308013102]⟩,⟨2,0x25290d3b615ef04e17c,0x110101010002,[.raw 2 0x35dddff 12 0x1320201380134012b020908]⟩,⟨2,0x89c92b9408bd3e1fa4,0x110101011002,[.raw 2 0x35ddd7f 10 0x1320203040138020204]⟩,⟨2,0x1b7923d9f023ae2a46c,0x200100111100,[.raw 2 0x3fdf55f 10 0x12b0201360135012c06]⟩,⟨2,0xa0c2ff6c43a7d73122,0x1001010120110,[.raw 2 0x1f777d7 12 0x136012e012b060132020304]⟩,⟨2,0x36295e7c370f35143c,0x1021010100110,[.raw 2 0x1f777d7 8 0x136020132020304]⟩,⟨2,0x138c7879daf12aa463c,0x1021010101110,[.raw 2 0x1f77757 8 0x136020304013202]⟩,⟨2,0x5d2eb5fb9053940ee2,0x1012010101110,[.raw 2 0x1df7757 8 0x136020304013302]⟩,⟨2,0x2bb57c44fbed6ffc3a,0x1001010100112,[.raw 2 0x1f777d7 10 0x1380202040132020304]⟩,⟨2,0x4420a80cc642b9c60,0x111021000011,[.raw 2 0x357dff5 14 0x12c0201360135012f012e012b0a]⟩,⟨2,0x467e3d7eca8ae49b5a,0x1200100111100,[.raw 2 0x1fdf55f 10 0x1360135012b06012c02]⟩,⟨2,0x127fc26bc38d14cb54a,0x1101021010011,[.raw 2 0x177ddf5 29 0x5380f350a330a30192e052c192b0127041a0419020e0c0d3219012f02]⟩,⟨2,0x2aee32e6dec74915c2,0x110101011102,[.raw 2 0x35ddd5f 27 0x53505340a330a3205300421062004180416020e0a031917013802]⟩,⟨2,0x173f6dc2baebbf99ddc,0x110101210100,[.raw 2 0x35ddddf 33 0x1af3601af3202933101af2e072a04290426282101fa20281505d5150138020304]⟩,⟨2,0xf47cabf265da935b66,0x110101211100,[.raw 2 0x35ddd5f 22 0x12a012901280127012614214620141a01af11013802]⟩,⟨2,0x1545485bb6a8db259e,0x1101201010011,[.raw 2 0x177ddf5 23 0x5380a350531052e041d02140211020e0a010f13012f02]⟩,⟨2,0x25e3087c25a7de4910,0x102101010001,[.raw 2 0x37dddfd 8 0x133020136020304]⟩,⟨2,0xb2575f0b3c2f11826e,0x1001010200011,[.raw 2 0x1f77ff5 22 0x13802012a012901280127012614214620141a01af11]⟩,⟨2,0x6aeb96a610b0307746,0x1001010201011,[.raw 2 0x1f77f75 33 0x13802030401af3601af3202933101af2e072a04290426282101fa20281505d515]⟩,⟨2,0x1d46846fc077ccc91b8,0x1000120111100,[.raw 2 0x1fdf55f 14 0x1360135012f012e012b0a012c02]⟩,⟨2,0x3c0cddacada580729e,0x100101210001,[.raw 2 0x37dddfd 23 0xf3805350533053205310620021f02190f110136020304]⟩,⟨2,0x54dcc5b12d9811e92,0x1010011001211,[.raw 2 0x1df5f75 10 0x1340201360133012b06]⟩,⟨2,0xcb09fd9d1a1867ba28,0x2001011010011,[.raw 2 0x3f75df5 8 0x12e020137020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6858.length) := [(0xf274a9d55fe7849a4a,3,38),(0x82e501c754593dbfd2,3,40),(0x50706099bcd7b9f7e,3,42),(0x1c89227ceb60d86f90,13,39),(0x18074f5c36db4a3be6c,13,43),(0x4657dd36a7132db5c4,13,44),(0x5c4e11d367f94359662,13,46),(0x31721c7f7f72b82dba6,13,51),(0xa1e5457f327452c45dc,13,53),(0x41303399068f623294,14,39),(0x5fbf54c24ff08de1c5e,14,48),(0x2c4f14e8b608c31c638,14,56),(0x12c8507bcec151ced96,15,43),(0x1bea3f93f696301b870,16,24),(0x1bec83e666e621a4e76,16,43),(0x1a46e7dea4afdf5a374,16,48),(0xae29062192f054e0e8,16,49),(0x6230d07879892bccf6,16,53),(0xb7870bb502677f81f0,17,17),(0x1a35d98c2ee86cd19b8,17,25),(0x726c76d5cdfc48f8c80,17,35),(0x2ec9bdf983b422bfd42,17,49),(0x22960fb6bd7dc9bd170,20,24),(0x133efaa99f476ab594,21,35),(0x43548570e81cbf5cd12,21,51),(0x170f0b02b682c80208,22,22),(0x36652d2123ca2a73d28,22,48),(0x1340b674f31c371a20,22,51),(0x8910cc2139a32227340,22,52),(0xba8bcf1157a8d5f5a0,24,24),(0x6a80b722d92e63199c,24,25),(0x646319fa8eb779f398,24,39),(0x187233588a291b02d20,24,47),(0x8f68e1ace939d18671a,24,53),(0xbd1b5afcef51efc7f18,24,56),(0xf7eef1fb33723fe8bc,25,46),(0x11328a64ae365bf4840,25,51),(0xa34a95d752edd1d8a,26,49),(0x71c4b1ea940d3b9a7a4,26,56),(0x503b73c5ff39ad07b4,29,29),(0xffbf31bab2b12ca4b8,29,31),(0x26c47cccbb928f6e3e0,29,36),(0xc8d87b145c2a4cc20c,29,39),(0x81a09c7311615b2e3ba,29,46),(0x3b7baf2d86a7bafea5c,29,47),(0x39fc282bdc8067db8a0,29,51),(0x233ecdac56e54e79e26,29,53),(0xc7a9aaa2ab5b86ae64,31,54),(0x1434c652fbce5de978,32,32),(0x595afa51cad0d3dcc4,32,39),(0x5e6b90705371781617c,32,47),(0x57ab243e6ef4a6dcc98,32,51),(0x18782c6c8ead4478ce,32,56),(0x405b5d9fc7196e840e8,33,49),(0xa4403d60c8305a490cc,33,53),(0x11e444578a6d0c40818,33,55),(0x17b594d5b9fe8f7e818,33,56),(0x5fd84a95c2916ffafe,39,48),(0x12f7175b39a33571b84,39,52),(0x78399cfeeb3463665f,39,54),(0x2ed9b4de3d5a1e180a,39,55),(0x16e6c4f92a118719ba,40,48),(0xa40186f56cf16030,42,52),(0x3ea9f5b796d9d9a6a79,43,53),(0x11b65382448daefcf792,47,50),(0x2287e21e8dcab72155b,49,53),(0x8d110492b65ad418eaf,54,56)]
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
theorem conclusion : AffineWireTree.Solves t6858 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6858

namespace W113Vega13.C00.N6862
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6862
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6862.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x2b8d3,0x120101010001,[.raw 2 0x37dddfd 10 0x132020135020c020306]⟩,⟨2,37455,0x10210101100,[.raw 2 0x3df775f 10 0x12f020133020c020106]⟩,⟨2,33343,0x10210101110,[.raw 2 0x3df7757 10 0x12f0201040133020c04]⟩,⟨2,23172,0x1012010101110,[.raw 2 0x1df7757 10 0x135020c020306013302]⟩,⟨2,75491,0x100100121100,[.raw 2 0x37df75f 8 0x12b02012e020a04]⟩,⟨2,66815,0x100100110200,[.raw 2 0x37df5ff 25 0x13102053805350f340533021d021602140211020e0a031415]⟩,⟨2,43215,0x100100111200,[.raw 2 0x37df57f 12 0x12b02013501340133020c08]⟩,⟨2,46786,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,20468,0x10210100110,[.raw 2 0x3df77d7 14 0x1360130012f060133020c020306]⟩,⟨2,25864,0x1101201010001,[.raw 2 0x177ddfd 10 0x133020c04012f020104]⟩,⟨2,69036,0x101201010001,[.raw 2 0x377ddfd 10 0x13302012f020c020106]⟩,⟨2,94381,0x10120101100,[.raw 2 0x3ddf75f 8 0x12f02012e020b04]⟩,⟨2,0x1b5ef,0x110020000111,[.raw 2 0x35fffd5 24 0x130027d386436192f192b0129032801271e1e1e1801c813]⟩,⟨2,32502,0x110020001111,[.raw 2 0x35fff55 27 0x1300203040538053614320531052f052e052d0127061906181915]⟩,⟨2,92984,0x1001010120110,[.raw 2 0x1f777d7 10 0x1370201040132020304]⟩,⟨2,6399,0x1101021010011,[.raw 2 0x177ddf5 8 0x12e020b04012f02]⟩,⟨2,41591,0x1001010120100,[.raw 2 0x1f777df 10 0x1370201320203020106]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6862.length) := [(3472,0,0),(7188,0,1),(7034,0,2),(7160,0,3),(5469,0,4),(8510,0,5),(7067,0,6),(6062,0,7),(6125,0,8),(6897,0,9),(7057,0,10),(7545,0,11),(7866,0,12),(0x507b4,0,56),(3396,1,1),(6832,1,2),(6796,1,3),(7169,1,4),(6700,1,5),(6777,1,6),(6796,1,7),(6769,1,8),(6849,1,9),(6789,1,10),(6765,1,11),(6784,1,12),(4188,2,2),(6832,2,3),(6263,2,4),(6444,2,5),(6723,2,6),(6566,2,7),(6850,2,8),(8264,2,9),(5931,2,10),(6639,2,11),(6568,2,12),(3390,3,3),(7165,3,4),(6840,3,5),(6753,3,6),(6774,3,7),(6796,3,8),(6776,3,9),(6847,3,10),(6797,3,11),(6794,3,12),(0x1ffea2,3,50),(0x4f266,3,52),(3119,4,4),(7190,4,5),(7300,4,6),(7501,4,7),(7430,4,8),(6345,4,9),(7698,4,10),(7380,4,11),(7177,4,12),(4204,5,5),(6405,5,6),(5934,5,7),(5654,5,8),(6072,5,9),(6824,5,10),(6475,5,11),(7372,5,12),(0xb010c,5,56),(3443,6,6),(6823,6,7),(6923,6,8),(6893,6,9),(6784,6,10),(6996,6,11),(6773,6,12),(4036,7,7),(7781,7,8),(6611,7,9),(7119,7,10),(6145,7,11),(6142,7,12),(3870,8,8),(6969,8,9),(6908,8,10),(6525,8,11),(6205,8,12),(4215,9,9),(5903,9,10),(6933,9,11),(6595,9,12),(3695,10,10),(6754,10,11),(6803,10,12),(3827,11,11),(7141,11,12),(3604,12,12),(0x9c356,12,36),(0x10397f,12,48),(0x137930,12,51),(0x14e9fc,12,52),(34237,15,56),(0x4a0ca,16,43),(0x39905,16,52),(0x3b274,16,54),(0x38735,17,49),(37844,18,52),(2024,20,39),(0x286c7,21,56),(0x96349,22,35),(17375,22,39),(8254,22,49),(0x2f267,22,56),(79828,24,35),(11712,24,39),(0x490c4,25,43),(0x2e459,25,49),(0x7a8c3,25,52),(0x96147,25,53),(0x35879,25,54),(0x78892,25,56),(0x27e97,26,35),(7611,26,39),(0x3e0e7,26,49),(89516,26,56),(0x2e849,28,56),(23938,29,29),(10575,29,50),(0x3addd,30,43),(78678,30,49),(0xa2bb5,32,36),(0x3baf2,32,51),(0x4d182,34,54),(0x5e127,35,48),(0x15ef8d,35,49),(0x2dbac4,35,51),(0x1a9375,35,52),(0x87558,36,52),(0x120f1b,36,53),(0x163ba6,36,54),(0x1b8812,36,55),(716,39,39),(7266,39,48),(25175,39,49),(25075,39,51),(0x1df1b,39,52),(81998,39,53),(32,41,56),(68725,43,47),(0x5d3ba,43,48),(0xc2321,43,52),(0x8dfcf,43,55),(0x21274,44,54),(46944,45,56),(0xafd1f,46,48),(0x56a43,47,47),(73270,47,49),(61138,47,53),(0x1ae2d,47,56),(0x120b86,48,48),(0x22028,48,52),(0x3e70f,49,53),(0x306c8,50,50),(0x90072,51,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(300,![12,1,39,0,-25,1,0,-22,-12,40,-26,6,4]),(1980,![2,-2,10,0,-7,21,-14,15,-2,-4,-5,-40,-10]),(276,![38,-1,-16,0,3,40,-6,-30,-32,-21,4,7,20])]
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
theorem conclusion : AffineWireTree.Solves t6862 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6862

namespace W113Vega13.C00.N6863
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6863
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6863.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 23 → CachedRows.Data := ![⟨2,72000,0x10210101100,[.raw 2 0x3df775f 10 0x12f020133020c020106]⟩,⟨2,15455,0x100100121100,[.raw 2 0x37df75f 8 0x12b02012e020a04]⟩,⟨2,78648,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x1dd57,0x100100111200,[.raw 2 0x37df57f 12 0x12b02013501340133020c08]⟩,⟨2,75404,0x10120101100,[.raw 2 0x3ddf75f 8 0x12f02012e020b04]⟩,⟨2,3439,0x1021010100110,[.raw 2 0x1f777d7 10 0x135020c040132020304]⟩,⟨2,66073,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,15157,0x1011011000211,[.raw 2 0x1d75ff5 12 0x13501340133020c08012b02]⟩,⟨2,0x246cd,0x120101010001,[.raw 2 0x37dddfd 10 0x132020135020c020306]⟩,⟨2,7272,0x120101011001,[.raw 2 0x37ddd7d 10 0x1320203040135020c04]⟩,⟨2,54324,0x1012010100110,[.raw 2 0x1df77d7 10 0x135020c040133020304]⟩,⟨2,36193,0x110101000112,[.raw 2 0x35ddfd7 12 0x1380134013306012d020304]⟩,⟨2,87548,0x110101001112,[.raw 2 0x35ddf57 12 0x13801340133020308012d02]⟩,⟨2,72794,0x1001010120110,[.raw 2 0x1f777d7 10 0x1370201040132020304]⟩,⟨2,6265,0x1001010121110,[.raw 2 0x1f77757 10 0x1370203020106013202]⟩,⟨2,21811,0x1001010110002,[.raw 2 0x1f775ff 12 0x12d02013801340133020308]⟩,⟨2,8953,0x1001010111200,[.raw 2 0x1f7757f 12 0x13702030401380134013306]⟩,⟨2,3827,0x101201010001,[.raw 2 0x377ddfd 10 0x13302012f020c020106]⟩,⟨2,13252,0x1101201010001,[.raw 2 0x177ddfd 10 0x133020c04012f020104]⟩,⟨2,12818,0x1101201010011,[.raw 2 0x177ddf5 10 0x133020c020106012f02]⟩,⟨2,10018,0x1101021010011,[.raw 2 0x177ddf5 8 0x12e020b04012f02]⟩,⟨2,32322,0x110010000121,[.raw 2 0x35f7fdd 8 0x130020136020304]⟩,⟨2,35031,0x110010001121,[.raw 2 0x35f7f5d 8 0x130020304013602]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6863.length) := [(4184,0,0),(8254,0,1),(8014,0,2),(8267,0,3),(8475,0,4),(8034,0,5),(8343,0,6),(8399,0,7),(8432,0,8),(8122,0,9),(8381,0,10),(7936,0,11),(8276,0,12),(4001,1,1),(8126,1,2),(8240,1,3),(7965,1,4),(8038,1,5),(7907,1,6),(8911,1,7),(8238,1,8),(8568,1,9),(8447,1,10),(7920,1,11),(8178,1,12),(0x749e6,1,51),(0x10b9d7,1,52),(3755,2,2),(8219,2,3),(8759,2,4),(8042,2,5),(8383,2,6),(8109,2,7),(8650,2,8),(7898,2,9),(8799,2,10),(8412,2,11),(7932,2,12),(4114,3,3),(8279,3,4),(8236,3,5),(8254,3,6),(8225,3,7),(8228,3,8),(8255,3,9),(8226,3,10),(8243,3,11),(8238,3,12),(0x85e41,3,15),(0x42638,3,18),(0x494b1,3,23),(0x6861c,3,32),(0x1b0643,3,43),(0x1ed3a5,3,49),(0x1ac926,3,50),(0x230220,3,52),(3527,4,4),(7869,4,5),(7056,4,6),(9436,4,7),(7416,4,8),(9574,4,9),(8318,4,10),(8569,4,11),(8447,4,12),(3999,5,5),(7647,5,6),(8767,5,7),(8064,5,8),(8734,5,9),(8729,5,10),(8656,5,11),(8052,5,12),(3573,6,6),(9866,6,7),(7654,6,8),(9624,6,9),(8598,6,10),(8207,6,11),(8357,6,12),(3127,7,7),(8678,7,8),(6968,7,9),(7616,7,10),(8535,7,11),(8497,7,12),(3708,8,8),(9197,8,9),(8150,8,10),(9001,8,11),(8499,8,12),(3392,9,9),(7940,9,10),(7523,9,11),(8139,9,12),(3817,10,10),(8173,10,11),(8385,10,12),(3470,11,11),(7778,11,12),(4104,12,12),(0x154363,12,46),(22628,12,48),(0x74301,12,52),(0x51024,13,51),(48263,17,48),(0x1917c,17,56),(12242,20,39),(16951,22,39),(0x44fc0,22,46),(96623,22,52),(0x65c04,24,35),(22289,24,39),(64235,24,48),(0x1e264,25,55),(0x4d289,29,36),(64075,29,48),(11238,29,50),(0xbbbc5,32,36),(0x44ae2,32,51),(44423,32,56),(0x73216,34,52),(0xf3069,35,43),(0x26d1ee,35,46),(0x2f472,35,49),(0x6d11d,35,51),(0xe48ac,35,53),(0x3cf35,35,54),(0x9d77e,36,53),(0x2d1153,36,55),(333,39,39),(68471,39,51),(0x18900,39,52),(34223,39,53),(22642,39,54),(27714,39,56),(0x89647,43,54),(0x6120f,44,52),(0x59385,46,54),(66032,47,53),(0xbcf7e,48,52),(29097,48,54),(0x694ff,48,55),(0x71f04,49,53),(0xec4ee,49,56),(19187,50,50),(0x41a08,51,52),(0xddcbf,51,54),(4644,51,56),(0x120ca2,52,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(281,![15,17,40,0,-17,19,10,-34,-31,10,-37,30,19]),(93354,![2,-3,-1,0,-1,4,1,0,-2,0,0,-4,0]),(18,![1,-10,6,0,-35,-14,-36,37,-23,40,11,17,1]),(11737,![2,-2,0,0,1,-1,-1,0,0,-2,0,0,4]),(53144,![1,2,3,0,-1,-1,-2,-2,1,1,-2,1,4]),(1029,![0,11,-20,0,11,-9,14,-22,-6,0,11,40,5]),(44624,![1,-4,-1,0,3,4,0,-1,-3,-1,-3,0,3]),(0x28f7d,![1,1,-1,0,-1,0,-1,2,-4,4,0,0,0]),(446,![24,18,-23,0,16,-27,40,8,7,1,-7,-38,31])]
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
theorem conclusion : AffineWireTree.Solves t6863 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6863

namespace W113Vega13.C00.N6864
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6864
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6864.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 25 → CachedRows.Data := ![⟨2,0xcc3b1cac4d77ca7660,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x1b26fdb425028b0540,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x5630cb9541f77798d8,0x10210101100,[.raw 2 0x3df775f 10 0x12f020133020c020106]⟩,⟨2,0x2af2861a4e24f9850,0x111021000011,[.raw 2 0x357dff5 12 0x12c02012f012e012b020c08]⟩,⟨2,0x50203953f16e1d6818,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,0x6356638632a0aa228,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x1113a5d0e9a9a2408,0x1000120111100,[.raw 2 0x1fdf55f 12 0x12f012e012b020c08012c02]⟩,⟨2,0x17c106ff82a892ec08,0x1010210101100,[.raw 2 0x1df775f 10 0x12f020c040133020104]⟩,⟨2,0x29d85f2c01db7f9238,0x110101000112,[.raw 2 0x35ddfd7 18 0x1370135013401330131020c0c012d020304]⟩,⟨2,0x4fcb1495f1a07c0388,0x110101001112,[.raw 2 0x35ddf57 25 0x143705350f340a330a31053002210216021404111915012d02]⟩,⟨2,0x60d430cb322eb33878,0x120101010001,[.raw 2 0x37dddfd 10 0x132020135020c020306]⟩,⟨2,0x17a2793d7e24b4b5f0,0x120101011001,[.raw 2 0x37ddd7d 10 0x1320203040135020c04]⟩,⟨2,0x3c3bdbeb208e318948,0x110101020001,[.raw 2 0x35ddffd 14 0x132020135012e012b020c02030a]⟩,⟨2,0x12dce6aea090206678,0x110101021001,[.raw 2 0x35ddf7d 14 0x1320203040135012e012b020c08]⟩,⟨2,0x258f2791effae97c28,0x102101010001,[.raw 2 0x37dddfd 10 0x133020135020c020306]⟩,⟨2,0x1a767191829eaee980,0x10120101100,[.raw 2 0x3ddf75f 8 0x12f02012e020b04]⟩,⟨2,0x213d0a2afaba712738,0x1001010111002,[.raw 2 0x1f7757f 18 0x12d02030401370135013401330131020c0c]⟩,⟨2,0x28d476776fb30ceb40,0x1011011201011,[.raw 2 0x1d75f75 30 0x3237193619353234192e0328022732230a1c14191e163203019619013102]⟩,⟨2,0x29186ddd796210a9b0,0x11011020011,[.raw 2 0x3d75ff5 14 0x1350132012e020308012b020c04]⟩,⟨2,0x19be00ebb4f232d938,0x1021010100110,[.raw 2 0x1f777d7 10 0x135020c040132020304]⟩,⟨2,0x23c3dfcc199e524ab8,0x1021010101110,[.raw 2 0x1f77757 10 0x135020c020306013202]⟩,⟨2,0x3ec7d94039f668ef20,0x1001210110100,[.raw 2 0x1f775df 31 0x1e3605351e3219311930052e052d012a34180815020f040e060d6e1b013702]⟩,⟨2,0x1e0591d82ddd7e8b8,0x1100101210001,[.raw 2 0x17dddfd 14 0x13302240223020c080135020304]⟩,⟨2,0x3be85a4c154d61ff80,0x110010000121,[.raw 2 0x35f7fdd 8 0x130020136020304]⟩,⟨2,0x487452819d0478cb48,0x1101021010011,[.raw 2 0x177ddf5 8 0x12e020b04012f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6864.length) := [(0x31a14fa8ae760874ca0,3,14),(0xc28341f0d1e0821948,3,40),(0xd47f4ccedf58a7740,12,39),(0xc9d174a8179dfa1690,13,46),(0x58b6bc94798575614c,13,50),(0x67e5bf6ed51e847ed8,13,51),(0x87b97b5ba067c07770,14,14),(0xfcb3dea15dac77c28,14,46),(0x2e338f4e1264c950f8,14,55),(0x5a472f7e72c1a9d98,16,43),(0x65f513a7a2c057b38,16,49),(0x69734fbf8e1f079100,17,17),(0x3f8d5f0bc760bb5d78,17,26),(0x3ac0e856e87c0edbd0,17,46),(0x2fca619e178460be2d0,17,49),(0xaea537e8bfb4d026e8,17,52),(0x1b5a98d1f01b2f61d30,17,54),(0x2ba22d6728733584ca0,17,55),(0xceab0bb72b6be1b08,19,49),(0x132d0a3f58476df2cd8,20,52),(0x79fcc78695f0bcb6a,22,39),(0x7b13daabf3041df620,22,46),(0x168aa77271104935400,22,49),(0x6c8a74d54c692eed10,22,52),(0x9698d48a816490ef10,23,53),(0x19c6565908af1cbdb2,24,39),(0x19456f60e2b062cd8,24,40),(0xa0daaa1331b9db4a88,24,45),(0xa1a301361c42bf9c28,24,47),(0x8073e2647a5a565210,24,55),(0x155ac17a48a46c6fb30,25,35),(0x7c11ec22962aaa13f8,25,53),(0x3e7aa1d11e3b18c01a0,26,35),(0x28e759a36f05a55e20,26,52),(0x11ba31c25e1cbb05550,28,46),(0x12f7d2085f5b0c89f2,29,39),(0x2d637aaf15f639641e0,29,46),(0x1acd7e83f8ac67dba0,29,48),(0x7852b47d05906c1f28,29,55),(0x1612a63e6d7ec838650,32,45),(0xc4e0740a0384720f00,32,49),(0xf8f1b1ef861b9344b8,32,50),(0x296f6c940d4d2ba7160,32,55),(0xcf10d3f856db043100,33,48),(0x1f67d7d256dfc82eab0,33,55),(0x187f8df810b4490a218,35,51),(0x5368beabbb7188286,38,50),(0x1d4ff6e5b6cf86491,39,48),(0x1fe153976d104d1b1a,39,49),(0x1ee457e3fc1d7e9b8d,39,51),(0x43fc1619aaba15254b,39,52),(0x47fc0f90c734ff9c79,39,53),(0x5934de690bed587cc,42,53),(0x1238b681c6e1a02b18,45,45),(0x22b1820ac54f8e28740,45,46),(0x2697d310ea95d7ce0,46,46),(0xaf386ead93bd04bf00,46,51),(0xff3852ef6786b1f2f2,47,50),(0x47bd84b89a3fc81ee08,47,53),(0x1efc9f3adde1881530,48,48),(0x44ffdcce18c1fdb514,49,54),(0x2af7b8ffd0821d4af74,50,50),(0x53512c9137cfe98bef4,51,53),(0x130d43e4b7cbccd1e3c,52,52),(0xd31be06db05c1c4360,52,54),(0x402ea5e738280e3b0c8,53,55)]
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
theorem conclusion : AffineWireTree.Solves t6864 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6864

namespace W113Vega13.C00.N6867
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6867
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6867.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,40722,0x1010210100110,[.raw 2 0x1df77d7 12 0x1350224020c060133020304]⟩,⟨2,99307,0x10210101100,[.raw 2 0x3df775f 10 0x12f020133020c020106]⟩,⟨2,49705,0x10210101110,[.raw 2 0x3df7757 10 0x12f0201040133020c04]⟩,⟨2,96912,0x100100110200,[.raw 2 0x37df5ff 25 0x131020537053514340a33052e021604140211020e14031915]⟩,⟨2,47210,0x100100111200,[.raw 2 0x37df57f 25 0x12b020f3805370a350a34142e021604140211020e0a0c1e15]⟩,⟨2,51415,0x1010210101100,[.raw 2 0x1df775f 10 0x12f020c040133020104]⟩,⟨2,0x1de4b,0x120101010001,[.raw 2 0x37dddfd 10 0x132020135020c020306]⟩,⟨2,38071,0x120101011001,[.raw 2 0x37ddd7d 10 0x1320203040135020c04]⟩,⟨2,14574,0x10110201100,[.raw 2 0x3dd7f5f 12 0x12f0201330223020c020108]⟩,⟨2,51936,0x1001010110002,[.raw 2 0x1f775ff 10 0x12d0201380203020106]⟩,⟨2,7758,0x1001010111002,[.raw 2 0x1f7757f 10 0x12d0203040138020104]⟩,⟨2,22875,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,31809,0x110101000112,[.raw 2 0x35ddfd7 10 0x138020104012d020304]⟩,⟨2,97703,0x110101001112,[.raw 2 0x35ddf57 10 0x1380203020106012d02]⟩,⟨2,77445,0x1101021010011,[.raw 2 0x177ddf5 8 0x12e020b04012f02]⟩,⟨2,34290,0x110101000201,[.raw 2 0x35ddffd 14 0x138020135012e012b020c02030a]⟩,⟨2,42994,0x1001010121110,[.raw 2 0x1f77757 14 0x135012e012b020c02030a013202]⟩,⟨2,72598,0x1011011000211,[.raw 2 0x1d75ff5 25 0xf3805370a350a34142e021604140211020e0a0c1e15012b02]⟩,⟨2,232,0x1011011001211,[.raw 2 0x1d75f75 25 0x537053514340a33052e021604140211020e14031915013102]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6867.length) := [(1601,0,0),(2262,0,1),(2107,0,2),(2760,0,3),(4086,0,4),(2858,0,5),(2816,0,6),(3266,0,7),(2607,0,8),(2185,0,9),(2869,0,10),(2385,0,11),(2597,0,12),(1402,1,1),(2491,1,2),(2920,1,3),(2878,1,4),(2966,1,5),(3210,1,6),(3304,1,7),(2977,1,8),(2539,1,9),(3221,1,10),(2953,1,11),(2761,1,12),(0xd1eca,1,17),(0x22062,1,39),(0xc8030,1,46),(0x16f559,1,48),(0x1aa1ae,1,49),(0x17a955,1,52),(0x2cb72d,1,55),(0x122c90,1,56),(1002,2,2),(2867,2,3),(3185,2,4),(3060,2,5),(3449,2,6),(3653,2,7),(2847,2,8),(2186,2,9),(3382,2,10),(2800,2,11),(2598,2,12),(1432,3,3),(2774,3,4),(2895,3,5),(2958,3,6),(2888,3,7),(2902,3,8),(2909,3,9),(2931,3,10),(2943,3,11),(2871,3,12),(0x719e8,3,16),(0x54ce4,3,33),(61089,3,50),(0xe9a6e,3,52),(0x1640b0,3,54),(0x2e6bdf,3,55),(1832,4,4),(2549,4,5),(2160,4,6),(2262,4,7),(2688,4,8),(3067,4,9),(2331,4,10),(2565,4,11),(2887,4,12),(1473,5,5),(2894,5,6),(2759,5,7),(2921,5,8),(3066,5,9),(2849,5,10),(2997,5,11),(2960,5,12),(1412,6,6),(2610,6,7),(3025,6,8),(3351,6,9),(2823,6,10),(3103,6,11),(3105,6,12),(1113,7,7),(2994,7,8),(3593,7,9),(2597,7,10),(3139,7,11),(3129,7,12),(1460,8,8),(2859,8,9),(3006,8,10),(2978,8,11),(2893,8,12),(1134,9,9),(3298,9,10),(2806,9,11),(2674,9,12),(1404,10,10),(3110,10,11),(3052,10,12),(1491,11,11),(2880,11,12),(1390,12,12),(0x1b5475,12,43),(0xa9057,12,51),(0xb5c58,12,52),(0x1b019b,12,54),(0x2faca,12,56),(0x2a491,15,54),(74546,16,54),(25896,16,56),(0x3d06e,19,46),(29488,20,39),(0x3a6ee,22,46),(0x26345,22,52),(10308,22,54),(0x32e21,24,35),(0x647da,24,36),(2953,24,39),(0x695ba,25,35),(9733,25,39),(15067,26,39),(0x6b25a,29,49),(0x4f482,29,52),(4492,31,39),(0x4a058,32,51),(0x1eb715,34,46),(0xaaf44,34,49),(0x10a60a,35,35),(0x17378b,35,46),(0x56c2d,35,51),(0x95c3b,35,53),(0x1212f1,35,54),(2166,36,39),(0x2487d2,36,43),(0x1b478b,36,52),(0xebf78,36,53),(0x1c47ca,36,55),(231,39,39),(17470,39,47),(59083,39,51),(30894,39,52),(16194,39,53),(36628,39,56),(0xfe2c0,43,43),(0x27feb,43,48),(0x7bc31,46,48),(0x2d3f4,47,54),(0x91d73,48,52),(21983,49,49),(0x28b6c,49,51),(0x128a6b,51,52),(0x293781,51,55),(0x86920,52,56),(0x13fa3f,53,54),(0x3c378,53,56),(0x4dd37,54,54),(0x63e95,55,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(497,![30,20,40,0,-21,-8,-21,-36,3,35,-20,8,13]),(964,![16,-40,-3,0,-23,36,5,7,-15,9,-13,-22,13]),(0x1881f,![1,2,-1,0,-1,0,-1,1,1,2,1,-4,-4])]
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
theorem conclusion : AffineWireTree.Solves t6867 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6867

namespace W113Vega13.C00.N6868
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6868
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6868.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0x4efd42e29b43d537a5d36,0x110101020001,[.raw 2 0x35ddffd 23 0x132020f380535053405310221021a02180211020e1413]⟩,⟨2,0x5292d3214806a086af1a0a,0x120101010001,[.raw 2 0x37dddfd 10 0x132020135020c020306]⟩,⟨2,0x836cea4249ca6d4bec312,0x120101011001,[.raw 2 0x37ddd7d 10 0x1320203040135020c04]⟩,⟨2,0x16a0752f57d381cd224d7e,0x10210101100,[.raw 2 0x3df775f 10 0x12f020133020c020106]⟩,⟨2,0x219556a667ef51786e1bd8,0x1010210101100,[.raw 2 0x1df775f 10 0x12f020c040133020104]⟩,⟨2,0xbbd941b2a724cce2a79a4,0x1012010101110,[.raw 2 0x1df7757 10 0x135020c020306013302]⟩,⟨2,0xcfe26dc9f99d1370b81b4,0x10210101110,[.raw 2 0x3df7757 10 0x12f0201040133020c04]⟩,⟨2,0x4fa51527380d2de765604,0x1012010100110,[.raw 2 0x1df77d7 10 0x135020c040133020304]⟩,⟨2,0x69b91c7a92a1ac7812c7e,0x100100111200,[.raw 2 0x37df57f 12 0x12b02013501340133020c08]⟩,⟨2,0x1246c9c8e58c73baa352c4,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0xf63e09084db75b25455da,0x1200100110100,[.raw 2 0x1fdf5df 10 0x131020c04012c020304]⟩,⟨2,0x294c21c70d0e2cb532e,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x49fd2bc6df82cee844d39e,0x110020000111,[.raw 2 0x35fffd5 14 0x1300201380133012f020c02060a]⟩,⟨2,0x159e7a15dbb956c3d72402,0x110101020101,[.raw 2 0x35ddfdd 23 0x1e37233405331e322331012a0a210a1802143c13013802]⟩,⟨2,0x2eaf614dc450082c8c9562,0x1001010121110,[.raw 2 0x1f77757 23 0xf380535053405310221021a02180211020e1413013202]⟩,⟨2,0x6139517a65ce8318f317a,0x11011000211,[.raw 2 0x3d75ff5 12 0x1350134013306012b020c04]⟩,⟨2,0xce193d8e0ff8f1de31308,0x1100100111200,[.raw 2 0x17df57f 12 0x12b020c0401350134013306]⟩,⟨2,0x1308c839655e6a8b1284a6,0x1011011020011,[.raw 2 0x1d75ff5 8 0x12e020a04012b02]⟩,⟨2,0x3b823db2c1173fff19e5e,0x1010021001111,[.raw 2 0x1dfdf55 25 0x13402643819367d334b3119304b2f192d022903270a0d7d15]⟩,⟨2,0x8d15d61e6faf1ac662aec,0x110021000111,[.raw 2 0x35fdfd5 14 0x13002060401380133012f020c08]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6868.length) := [(0x30202a724a2bd34431958c,1,33),(0x8f0f29d74f99d8565820c,1,39),(0xf3b7c70de5714225adfae,3,40),(0x10cf6d7d23898fe821bc00,3,41),(0x7122800da8957f192deb8,14,49),(0x4628b519b3d9770deff386,15,52),(0x833a460ac2ac8b76ad2bc0,16,49),(0x29ecc35a5cea52bef66cd8,16,52),(0x4e025f39379ff68fdef774,16,54),(0x2c681e7ddf8a2aba48b67c,17,35),(0x45cbe15c410062951c5bdc,17,49),(0x4238e4974575aafa53dcf0,17,54),(0xa385abc321d6277f82bf18,18,35),(0x11c1b58740434c6e4c3012,19,48),(0x1ca2cf90d2b91beddb0696,19,49),(0x10c54e54b5d8f74cfca4d4,20,39),(0x6bec375f0cf78ac3e694b6,20,46),(0x7f6c0a0a5aac335b8d6f4,22,25),(0xa1252b2bb4aef48b27fa4,22,39),(0xb96177571491dde83a92a0,22,46),(0xbf134345ffc072c8b6444e,22,54),(0x386d67d6bbe87995f23e8c,23,52),(0x50258fd5e2ccc8856f134,23,55),(0x5a2eb8ad089a6135fd3acc,24,35),(0x17f9886664865d2a7c94cfc,24,36),(0xb92c18b8d2bfe40b6235de,24,56),(0x1fa042781a2a7d883b3f70,25,25),(0x75ed66170a45693101dc48,25,47),(0x1d76e711c5eb87b63e34fc,25,51),(0x2211ec1329ee0bdc2ec09c,25,52),(0xb71282c3f0e6fcc3cead8,25,53),(0x89e32139d944e576252b54,26,35),(0x7be1ddd84156aecb61afdc,26,49),(0x1aada6d9a1ff62ec0ac646,26,52),(0x22051cc7f7534e6076831a,27,56),(0x1c0c1be29a1e3fbad61298,29,29),(0x1dfc5d4e317db13184cf8,29,39),(0x5bdd83b1bd56a83dc7255a,29,51),(0x31efa1e79934fd9cf7c732,29,56),(0x65692d41bc8cb0c9f89a66,30,52),(0x9967c63a1e0230a0874b44,31,55),(0xe08438e4a6ed788ac716da,31,56),(0x4851e6c85c5a6e2cb6110c,32,36),(0xcfea5f1fa67b3fa1a0186,32,47),(0xb48413aa0e32711998efba,32,51),(0xbe57f884af064114b17d00,33,36),(0x2a492edacd66143317e12,33,39),(0x3f7e12823cdd25614d16ea,33,48),(0x3667c403c30c2a20dfd0d4,33,49),(0x69002a670ebef248e1b9ac,33,52),(0x51116022a9a1ed5296d00,35,42),(0x2233c645ea6a4324243eb6,35,51),(0x62f849f85acd5ef8a52f4,36,38),(0x48bcd9083f8159b8f218c2,36,53),(0x1d8e94bba9dd967cbc7f280,36,55),(0x714baae5e7d523b59634,39,39),(0xd9759af562131754764c9,39,48),(0x2e65eae5be414ce75c141a,39,49),(0x27a2f1e6b8fc4a50441c16,39,51),(0x37c345107c2ecac373a571,39,52),(0x1099a22d24b0a3b0021b81,39,53),(0x62df418c32e40582c270a,42,56),(0x1d32c9098bd0f7a8095358e,47,47),(0x713596addcef9bb54cf7a8,47,55),(0x17c8549d2064ef0014349cc,48,48),(0x109ab4602bbb329061d591,48,56),(0xdfb5d70f093adec9c94105,50,55),(0x6b95cb93aaa9d1bce20de,50,56),(0x10a58d041c4e3f70fbe0ddc,51,53),(0x98f5ac9763c815d1d3ca8,51,55),(0x4b29eca05ff5eb44ea0010,51,56),(0xb6cfb1eff5537de24c2391,54,55)]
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
theorem conclusion : AffineWireTree.Solves t6868 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6868

namespace W113Vega13.C00.N6869
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6869
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6869.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x334676f6d3596b21a,0x1010210101100,[.raw 2 0x1df775f 10 0x12f020c040133020104]⟩,⟨2,0x1e11f99c22ef902c8,0x1021010101110,[.raw 2 0x1f77757 10 0x135020c020306013202]⟩,⟨2,0x41d5ae7f755c0cf08,0x1021010100110,[.raw 2 0x1f777d7 10 0x135020c040132020304]⟩,⟨2,0x6350ec42053cc2f1e,0x1012010101110,[.raw 2 0x1df7757 10 0x135020c020306013302]⟩,⟨2,0x3c05e86f672cdf67c,0x100100121100,[.raw 2 0x37df75f 8 0x12b02012e020a04]⟩,⟨2,0x3ac4c383b8786cbfc,0x10210101100,[.raw 2 0x3df775f 10 0x12f020133020c020106]⟩,⟨2,0x5a88b929d15bd42b0,0x120101010001,[.raw 2 0x37dddfd 10 0x132020135020c020306]⟩,⟨2,0xb6cf8ef3448b80e8a,0x110201010001,[.raw 2 0x35fddfd 8 0x132020137020904]⟩,⟨2,0x2b78dccca0ad22390,0x110201011001,[.raw 2 0x35fdd7d 14 0x132020304013701350133020c08]⟩,⟨2,0x736aab7f9d5463886,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x34650f445d5501c1e,0x10120101100,[.raw 2 0x3ddf75f 8 0x12f02012e020b04]⟩,⟨2,0xab681ffeb55feba4,0x1001010120110,[.raw 2 0x1f777d7 14 0x135012e012b020c080132020304]⟩,⟨2,0x2392fc6e6c602e068,0x1001010121110,[.raw 2 0x1f77757 14 0x135012e012b020c02030a013202]⟩,⟨2,0xaa20eb0965340b58,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x18ffe8840f56cde72,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,0x4f5ba40f0a8ddc6b2,0x1011011020011,[.raw 2 0x1d75ff5 8 0x12e020a04012b02]⟩,⟨2,0xf08b86870589e6a8,0x11011000211,[.raw 2 0x3d75ff5 12 0x1350134013306012b020c04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6869.length) := [(0x4b183d9e50e0b2104,3,38),(0x46f9df759ca483a6a,3,39),(0xab681ffeb55feba4,3,40),(0x4d75f866116d7dd56,3,41),(0xb86c05444f6de542c,12,17),(0x116031b95a23ef80b0,12,39),(0x31c3f0fd3028e506,12,55),(0x23c5d33a5b855054d8,13,46),(0xe9d17e9704e0cb3d4,13,51),(0x18b48473f181084688,13,54),(0x1a3ff1ae834a9559e4,13,55),(0x5c674dc89dca52d04,14,54),(0x1400c94635465b33e,15,46),(0x3579751b4d2d79f7c,15,55),(0x12b72739f537fa4c2,16,43),(0x4e423c5a6d84456c8,16,52),(0x1445d161d6afd9ef6e,16,54),(0x4ef62ef48485a0946c,17,35),(0x46c723cccc6a5dae,17,39),(0x1f7c6699f71314cb6,17,48),(0x8a264480c5f6f5bb8,17,51),(0x34ba8d6ca52838264,17,54),(0x37c6611c9bb412403c,17,55),(0xda5ec5c9e1c3ebadc,18,46),(0xe67ccee971c0c2850,18,51),(0xaf2f74c2716a62c4,18,52),(0xa6f20cbe90da73116,19,46),(0x1e82afb30577764942,19,49),(0x1376edbbe3466ca81a,19,52),(0xebe5d300a529326,20,39),(0x1eaa429b606c8b5628,20,46),(0xac7d0649a27bdeb38,20,55),(0x24a2d722b90daa1ff4,21,35),(0xd3819ee2e5a3bde60,22,46),(0x2102fe55dd60628832,22,54),(0x1bc95d7fd9acf0ba5c,23,35),(0x2cfbaf6c82a50e4dc,24,25),(0x244e36237771921d28,24,35),(0x1658e99320065d324,24,39),(0x1cf6c855dc5fc0d6,24,46),(0x1135450ffdb011f24e,24,55),(0x4638ab393c8dd5afc,25,47),(0xfd1c14edc8e25312,25,51),(0xeef7d0b0c62632c08,25,53),(0x10d641baa4a04b125c,25,54),(0x88996d789c224305a,26,49),(0x119a9a1bfa308a874,29,29),(0x2bbe136f0fe6b673a,29,39),(0x12571bd36366658868,29,46),(0x157a2a1c6d67be6126,29,51),(0x115e369302d73515fc,30,52),(0x219d9fef55f2633bc,31,35),(0x8f3ac70e1730085d4,32,35),(0x1cc15ce9369eee25fc,32,51),(0x123867678c4159bd2,32,52),(0x127b930946b3c5025a,32,54),(0x589e4ab083354a808,32,55),(0x10eb5c0904a2a440ae,33,52),(0x4d9fb65cce9a4806c0,35,51),(0x17ed8a04db00c0124a,35,52),(0x3a730e10aeba066e7e,36,53),(0x3383a8061044fe03d,38,51),(0x18b35ab58ade8619d,38,54),(0x280593e7fa8ba1c55,38,55),(0x35ebc47a0ab461e,39,39),(0x6b248b042cc5d578,39,52),(0x7285ebcdcdc885ac3,39,53),(0x672f5f2a7f8c4097,39,54),(0xc48086a2c888d560,41,46),(0x17b1a85c9fc94aec00,44,53),(0x1c1ba1ac1fe4187ca0,45,46),(0x288023c126854902e9,47,47),(0x19b3534d430548b34e,47,50),(0xf95c3afa5bd4097b1,52,52),(0x13f81d87384ccc6449,53,55)]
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
theorem conclusion : AffineWireTree.Solves t6869 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6869

namespace W113Vega13.C00.N6873
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6873
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6873.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x297c5,0x110101021100,[.raw 2 0x35ddf5f 8 0x13502012d020104]⟩,⟨2,2242,0x110101021110,[.raw 2 0x35ddf57 8 0x135020104012d02]⟩,⟨2,62398,0x1101201010011,[.raw 2 0x177ddf5 10 0x133020c020106012f02]⟩,⟨2,0x2b3aa,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,25072,0x100100121100,[.raw 2 0x37df75f 8 0x12b02012e020a04]⟩,⟨2,24174,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x2e737,0x1001010120001,[.raw 2 0x1f777fd 8 0x12d020135020104]⟩,⟨2,0x1fffd,0x101201010001,[.raw 2 0x377ddfd 10 0x13302012f020c020106]⟩,⟨2,18140,0x1200101011001,[.raw 2 0x1fddd7d 29 0x137020f3519341930052f0f2e01271e23021d021a0416021502141e19]⟩,⟨2,74886,0x1210010001111,[.raw 2 0x1df7f55 12 0x130020c0203060134020604]⟩,⟨2,4308,0x1010210101110,[.raw 2 0x1df7757 10 0x12f020c020106013302]⟩,⟨2,89243,0x1101021010011,[.raw 2 0x177ddf5 29 0x23370a340f3323302d2e0a2c192b02270a1a0a190411140d5f19012f02]⟩,⟨2,21116,0x1201101111000,[.raw 2 0x1f5d57f 12 0x134020c0206020308013002]⟩,⟨2,10099,0x1001010120011,[.raw 2 0x1f777f5 8 0x12d020104013502]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6873.length) := [(5319,0,0),(9676,0,1),(9963,0,2),(10294,0,3),(10069,0,4),(10221,0,5),(10577,0,6),(10507,0,7),(9589,0,8),(10286,0,9),(10179,0,10),(10603,0,11),(9473,0,12),(5217,1,1),(10235,1,2),(10044,1,3),(11345,1,4),(10760,1,5),(11441,1,6),(8951,1,7),(10438,1,8),(9488,1,9),(11351,1,10),(9345,1,11),(10383,1,12),(0x3cb01b,1,35),(0x1f1de5,1,55),(4480,2,2),(10277,2,3),(10292,2,4),(10630,2,5),(10156,2,6),(11252,2,7),(10010,2,8),(9325,2,9),(10356,2,10),(10262,2,11),(10058,2,12),(5155,3,3),(9855,3,4),(10080,3,5),(9942,3,6),(10631,3,7),(10122,3,8),(10432,3,9),(9985,3,10),(10435,3,11),(0x45cf05,3,12),(0x41407,3,21),(0x1c372d,3,22),(6394,3,32),(0xe3925,3,35),(0x7e1ec,3,47),(0x63723,3,49),(0x28c80e,3,50),(0x372266,3,52),(0x1abcf1,3,55),(5455,4,4),(10414,4,5),(10086,4,6),(9236,4,7),(10940,4,8),(9811,4,9),(10272,4,10),(9800,4,11),(10970,4,12),(0x199214,4,55),(5597,5,5),(11534,5,6),(9010,5,7),(9810,5,8),(9751,5,9),(10418,5,10),(10198,5,11),(9584,5,12),(5543,6,6),(9514,6,7),(9592,6,8),(9403,6,9),(9712,6,10),(10650,6,11),(9386,6,12),(5418,7,7),(10122,7,8),(11783,7,9),(9850,7,10),(10658,7,11),(10132,7,12),(5623,8,8),(10035,8,9),(10706,8,10),(9436,8,11),(11442,8,12),(5199,9,9),(9957,9,10),(10459,9,11),(10265,9,12),(4874,10,10),(10170,10,11),(10792,10,12),(5313,11,11),(9278,11,12),(5877,12,12),(0x37a37e,12,55),(11330,17,29),(4889,20,39),(6251,22,39),(0x140d70,22,46),(0x338a7,22,48),(0x27016,22,51),(0x3a6d4,22,52),(0x85e45,22,53),(77629,24,47),(54050,24,55),(505,25,39),(0xbda3d,25,46),(77870,25,48),(0x10e150,25,52),(0x2fca7,26,52),(74664,29,33),(5591,29,39),(92972,29,49),(0x4db6b,29,51),(0x8f86a,29,53),(89879,32,52),(32931,33,39),(0x200b3,33,52),(0x77654,35,43),(0x18915,35,46),(0x15ab4c,35,47),(17955,35,48),(0xb676f,35,51),(32847,35,52),(0x22953a,35,53),(0x13cbeb,35,55),(0x53fa4,36,46),(47878,39,46),(22575,39,47),(26951,39,49),(0x100421,43,55),(0x1b7853,44,46),(54350,44,49),(0x2e8a5,45,47),(0xdee79,46,47),(0x25435,46,48),(0x3499a,46,52),(0x34b509,46,55),(0xc5ad8,47,47),(0x3e6f7,47,48),(3883,47,51),(0x572dd,47,52),(0x149641,47,55),(0x8a4f7,48,48),(0x52bc8,48,50),(0x16ab90,48,55),(0xb1a6b,50,51),(0x9ef05,51,51),(0x8adc9,51,53),(0x940b5,52,55),(0xc4181,53,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(2889,![1,0,4,0,0,-1,0,-3,0,3,0,0,0]),(775,![6,-3,40,0,-5,-11,5,-30,4,26,-3,0,1]),(353,![14,3,3,0,-13,27,34,-9,-32,-9,-8,19,-40]),(600,![13,-37,1,11,-28,-24,-20,40,-15,28,-14,19,-14]),(27216,![1,4,0,-1,-2,1,-3,0,0,0,-3,2,1]),(385,![11,40,3,-7,-17,8,-26,2,5,-2,-35,16,8]),(0x37768,![4,1,-2,0,2,-3,2,-1,-1,1,-1,0,1])]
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
theorem conclusion : AffineWireTree.Solves t6873 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6873

namespace W113Vega13.C00.N6874
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6874
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6874.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 23 → CachedRows.Data := ![⟨2,98612,0x110101021110,[.raw 2 0x35ddf57 8 0x135020104012d02]⟩,⟨2,0x31df3,0x120101010001,[.raw 2 0x37dddfd 10 0x132020137020c020306]⟩,⟨2,0x347ec,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,68661,0x1021010100110,[.raw 2 0x1f777d7 10 0x137020c040132020304]⟩,⟨2,9031,0x1101001210011,[.raw 2 0x177ddf5 12 0x1330223020c020108012f02]⟩,⟨2,50658,0x1001010120001,[.raw 2 0x1f777fd 8 0x12d020135020104]⟩,⟨2,5342,0x101201010011,[.raw 2 0x377ddf5 10 0x133020104012f020c04]⟩,⟨2,8809,0x1101201010011,[.raw 2 0x177ddf5 10 0x133020c020106012f02]⟩,⟨2,50303,0x10110201100,[.raw 2 0x3dd7f5f 12 0x12f0201330223020c020108]⟩,⟨2,15493,0x10210101100,[.raw 2 0x3df775f 10 0x12f020133020c020106]⟩,⟨2,5855,0x1010210101100,[.raw 2 0x1df775f 10 0x12f020c040133020104]⟩,⟨2,15172,0x1010210101110,[.raw 2 0x1df7757 10 0x12f020c020106013302]⟩,⟨2,34708,0x100100120100,[.raw 2 0x37df7df 10 0x13102012e020a020306]⟩,⟨2,20459,0x1101001211001,[.raw 2 0x177dd7d 14 0x1330223020c0203080137022404]⟩,⟨2,0x1aca0,0x210010000111,[.raw 2 0x3df7fd5 12 0x130020134020c0206020308]⟩,⟨2,18082,0x210010001111,[.raw 2 0x3df7f55 12 0x1300203040134020c020606]⟩,⟨2,9427,0x110020000111,[.raw 2 0x35fffd5 16 0x130020134012f012e020c020602030c]⟩,⟨2,12587,0x1001010120110,[.raw 2 0x1f777d7 14 0x137012e012b020c080132020304]⟩,⟨2,18698,0x1001010121110,[.raw 2 0x1f77757 14 0x137012e012b020c02030a013202]⟩,⟨2,3715,0x1201101110000,[.raw 2 0x1f5d5ff 12 0x134020c0206060130020304]⟩,⟨2,16357,0x1101001210001,[.raw 2 0x177ddfd 12 0x1330223020c06012f020104]⟩,⟨2,4637,0x1101021010011,[.raw 2 0x177ddf5 8 0x12e020b04012f02]⟩,⟨2,4371,0x1001121111000,[.raw 2 0x1f5d57f 16 0x134012f012e020c020602030c013002]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6874.length) := [(5303,0,0),(9710,0,1),(10366,0,2),(10145,0,3),(9982,0,4),(9572,0,5),(10268,0,6),(10446,0,7),(9760,0,8),(10332,0,9),(10910,0,10),(10614,0,11),(9914,0,12),(5456,1,1),(10400,1,2),(10243,1,3),(9996,1,4),(9888,1,5),(10216,1,6),(10288,1,7),(10874,1,8),(10504,1,9),(9972,1,10),(10326,1,11),(10792,1,12),(0x96f63,1,50),(0xaa348,1,51),(0x7338c,1,54),(4999,2,2),(10263,2,3),(11006,2,4),(11093,2,5),(10514,2,6),(9524,2,7),(9970,2,8),(9843,2,9),(10004,2,10),(10180,2,11),(9934,2,12),(0x18f35,2,39),(5147,3,3),(10186,3,4),(10258,3,5),(10300,3,6),(10291,3,7),(10284,3,8),(10280,3,9),(10263,3,10),(10236,3,11),(10283,3,12),(0x2cf62,3,15),(0x8b199,3,22),(3432,3,28),(38480,3,40),(0x12de60,3,45),(0x1e4b6f,3,48),(0x1b7376,3,50),(0x19e88a,3,53),(0x100838,3,54),(4736,4,4),(9715,4,5),(10324,4,6),(10520,4,7),(9560,4,8),(10803,4,9),(10660,4,10),(10746,4,11),(10210,4,12),(5565,5,5),(10208,5,6),(10558,5,7),(9539,5,8),(10824,5,9),(9664,5,10),(10054,5,11),(10392,5,12),(5256,6,6),(9770,6,7),(9743,6,8),(10251,6,9),(10534,6,10),(10652,6,11),(10000,6,12),(12821,6,48),(5376,7,7),(11149,7,8),(9857,7,9),(9750,7,10),(9366,7,11),(10518,7,12),(5890,8,8),(10492,8,9),(9797,8,10),(9765,8,11),(11205,8,12),(4928,9,9),(9923,9,10),(9957,9,11),(10179,9,12),(5567,10,10),(10804,10,11),(9672,10,12),(5416,11,11),(9748,11,12),(5388,12,12),(0x1d4490,12,36),(25608,12,39),(0x2c38d,12,48),(0x1de00e,12,51),(0x172e27,12,54),(0x2e7b7,18,43),(0x658af,18,46),(12206,20,39),(86638,22,36),(29528,22,39),(0x2c609,22,43),(15965,22,46),(0x8376d,24,35),(0x7ae47,24,36),(825,25,46),(4033,26,36),(0x441c7,29,53),(40521,31,53),(0x27209,33,35),(2823,33,39),(38047,33,50),(0x41481b,35,36),(0x1adac1,35,43),(0x1bd4e7,35,51),(87247,35,54),(17391,36,45),(0x1a2d81,36,46),(0x193f1,36,48),(0x10d03d,36,49),(0x49422,36,52),(0x478554,36,53),(0x128ff1,36,55),(19396,39,48),(6891,39,49),(28511,39,53),(16404,39,55),(18164,43,51),(0x12cccb,44,46),(0x98a33,44,53),(0x75086,45,46),(0xbe15e,46,48),(39741,46,51),(0x3f0a7,47,49),(0x566a0,47,52),(0xd668a,48,48),(0x5b6dc,48,54),(0xfa1eb,51,52),(0xf4295,51,53),(0x550f4,52,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(63058,![2,-4,-1,0,0,1,-2,3,-1,-1,1,-2,-1]),(1290,![21,-40,-12,0,-4,5,-16,30,-7,-7,7,-21,-10]),(147,![19,11,-33,0,40,24,2,-24,14,-30,-9,-14,-11]),(1486,![15,6,-16,0,1,-40,-1,2,20,-7,23,10,1]),(923,![14,-15,10,0,10,-1,16,-24,-40,-3,26,24,-25])]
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
theorem conclusion : AffineWireTree.Solves t6874 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6874

namespace W113Vega13.C00.N6875
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6875
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6875.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0x17d3d30d95f339ae40,0x110101021100,[.raw 2 0x35ddf5f 8 0x13502012e022204]⟩,⟨2,0x59df37350f2e32fb80,0x120101010001,[.raw 2 0x37dddfd 12 0x132020136020c0203020208]⟩,⟨2,0x195a2529bd41891a0,0x1120101010001,[.raw 2 0x17dddfd 12 0x132020c0401360203020206]⟩,⟨2,0x2941c7a430c1f5a3c0,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x6f800200c72fa0260,0x1001010120001,[.raw 2 0x1f777fd 8 0x12d020135020104]⟩,⟨2,0x113558a459d79b54a0,0x210010001111,[.raw 2 0x3df7f55 12 0x1300203040134020c020606]⟩,⟨2,0x339729f85586d8ae0,0x110101020101,[.raw 2 0x35ddfdd 16 0x1320202040136012e012b020c02030a]⟩,⟨2,0x18859999868cf6c500,0x1001020110001,[.raw 2 0x1f7f5fd 25 0x12d020a3614350530142e0a2b01270a240a1f02100a032815]⟩,⟨2,0x10953349ee15d0ae00,0x110101021110,[.raw 2 0x35ddf57 8 0x135020104012d02]⟩,⟨2,0x20cb1280362210fb40,0x11010200011,[.raw 2 0x3d77ff5 12 0x136020004012b020c020606]⟩,⟨2,0x6d0dec1640f3396a0,0x11011200011,[.raw 2 0x3d75ff5 25 0xf360a3305320a240a23021f021906161e061413012b020c04]⟩,⟨2,0x1987251d6c779ba480,0x110121001110,[.raw 2 0x35ddf57 25 0xa3614350530142e0a2b01270a240a1f02100a032815012d02]⟩,⟨2,0x14cd275f24165a56c0,0x210010000111,[.raw 2 0x3df7fd5 12 0x130020134020c0206020308]⟩,⟨2,0x1bbc72979723dac7c0,0x110020000111,[.raw 2 0x35fffd5 16 0x130020134012f012e020c020602030c]⟩,⟨2,0x184a8abe7d5f490920,0x10120101100,[.raw 2 0x3ddf75f 8 0x12f02012e020b04]⟩,⟨2,0xabbc6f795051f3be0,0x21010101110,[.raw 2 0x3f77757 12 0x13602030202060132020c04]⟩,⟨2,0x1c4f26c9c07e94d140,0x1021010100110,[.raw 2 0x1f777d7 12 0x136020c0202060132020304]⟩,⟨2,0x1011fff446491ce300,0x1001010121110,[.raw 2 0x1f77757 16 0x136012e012b020c020302020c013202]⟩,⟨2,0x1f3f2fa5562b9a4d40,0x1201101110000,[.raw 2 0x1f5d5ff 12 0x134020c0206060130020304]⟩,⟨2,0x4387f0f962fd67a0,0x1001121110000,[.raw 2 0x1f5d5ff 16 0x134012f012e020c02060a0130020304]⟩,⟨2,0x83708f9b75b8b98a0,0x1001121111000,[.raw 2 0x1f5d57f 16 0x134012f012e020c020602030c013002]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6875.length) := [(0x3722ea0ef1b34a6800,2,39),(0x9d3730d02ac3b24f80,3,14),(0xd481fd0264e888380,3,15),(0x91edac4ed67b349f00,3,22),(0x6ac36f9feca5da1540,3,24),(0x465c0a37af30385cc0,3,27),(0x2039da7d07ef706cc0,3,40),(0x108955b753a36474c0,3,42),(0x1ad08848e07ddacb580,3,48),(0x1471cb7c4b2609d85c0,12,14),(0x31522d2fbe882e5dc0,12,21),(0x10299190641325620,12,39),(0xeb28eeda75e419900,12,42),(0x27d4eea705bf3963c0,13,51),(0x993e74d957c9719fc0,17,49),(0xde63df0cc4e8c52c0,17,51),(0x6801b315f55b41900,18,24),(0x3fe84b7ee4f27bf920,18,53),(0x1058781ec1164e77e0,19,46),(0x4b3cc243faa41983e0,19,49),(0x11e82dc67c37a5761a,19,54),(0x6f8cc7e18fe0debe0,20,39),(0x431c4d4f3baec3d80,21,39),(0x3c1379abcd1055ef04,21,54),(0xacc7be16d91e6680,22,39),(0x75fb28d157a3e93980,22,43),(0x400b802432640c7c0,22,46),(0x579c9bba60dc4cb800,23,46),(0x2a6b90ebb54d381ba6,23,54),(0xda743b11543dec4780,24,35),(0x1796519fcf076841900,24,36),(0x149c83ebeb7d78e860,25,49),(0x13a5f6919d9b5a63e0,25,50),(0x5e8477cc7210e7d20,25,51),(0xaef437a30fc05eed6,25,54),(0x4a999ef3f62b4f8880,26,43),(0x64a3178f0147c06420,26,46),(0xe7f4fb2a9521f3b60,26,48),(0x3d816df0fb2086cac0,26,51),(0x8a079da07ba8272ce0,29,46),(0x3a8addab59af6f070,29,54),(0x52f4697154940efd20,31,46),(0x6d52d88d4c052f5b80,31,48),(0x344ced3bbbd4d4f0a0,31,53),(0x20162284495cb44bfa,31,54),(0xd14872142f3e6b8c40,32,36),(0xace5031229c6664260,32,51),(0xbf0c392a2b4b2f760,33,39),(0x2b54033994a42cbe20,33,46),(0x60e18103265be363c0,33,48),(0xf1addfb498de5e4920,33,50),(0x87ec35f5aa19ac7c0,33,52),(0x27fec5c9820486a380,33,53),(0x3c19c2f1f284a61e3c,33,54),(0x4292da0520543100,36,38),(0x27dff6d1d61bd877160,36,53),(0x4a8d8224f9eaed2fa2,36,54),(0x33481b7ee3a061a00,38,51),(0xab26d4e445c1f650,39,39),(0xa832ae87919cb3d00,39,49),(0xc623977b8fd883c10,39,51),(0xa846a02c6091d37e0,42,46),(0x11362ba6993a9f647d,42,54),(0x1b36679636645339c0,43,49),(0x4fea905d26ba328a80,45,45),(0xd67a724f94f3b31230,47,47),(0x131b240819c2ecd480,47,54),(0x1572be933897a7f5e00,48,48),(0x5136754b52e91d2110,50,50),(0x8cf861be3c5059c68,50,54),(0xb61ab28f198d46c779,51,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t6875 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6875

namespace W113Vega13.C00.N6876
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6876
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6876.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0xff0596dd4b9e005baf4d8,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x2f0cbd3cc8fa546263682,0x1001010100112,[.raw 2 0x1f777d7 10 0x1350202040132020304]⟩,⟨2,0x5c5a9d9e49a6aaf07eb66,0x1001010101112,[.raw 2 0x1f77757 10 0x1350203020206013202]⟩,⟨2,0x1b6ad71a9e9c1942ca7c,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,0x53ae914f45399cf3fa1a8,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x3a4ae7283722342c028ac,0x1011011200011,[.raw 2 0x1d75ff5 10 0x135020a020606012b02]⟩,⟨2,0x92704a41c864e1e74d582,0x110101010002,[.raw 2 0x35dddff 10 0x1320201350203020206]⟩,⟨2,0x15e1b7554811545fb1b0a,0x110101011002,[.raw 2 0x35ddd7f 10 0x1320203040135020204]⟩,⟨2,0x2ddf66e99a5fce8d84720,0x1011010200011,[.raw 2 0x1d77ff5 10 0x135020a04012b020604]⟩,⟨2,0x430979297d594064592bc,0x1101021010011,[.raw 2 0x177ddf5 8 0x12e020b04012f02]⟩,⟨2,0xda21da8305bbd0651a3a,0x1001010200011,[.raw 2 0x1f77ff5 22 0x13502012a012901280127012614214620141a01af11]⟩,⟨2,0x3b62b6ce545788672b16,0x1001010101012,[.raw 2 0x1f77777 10 0x1350203040132020204]⟩,⟨2,0xc119d4c29afe73d9cab8,0x101201010011,[.raw 2 0x377ddf5 10 0x133020104012f020c04]⟩,⟨2,0x18b541f6873ab01622478,0x1101201010011,[.raw 2 0x177ddf5 10 0x133020c020106012f02]⟩,⟨2,0xeac58635e8f146cb55c4,0x1001120110000,[.raw 2 0x1f5f5ff 16 0x134012f012e020c0801300206020306]⟩,⟨2,0x19b233517a8a031dd2c7e,0x110021000111,[.raw 2 0x35fdfd5 16 0x1300206040134012f012e020c02030a]⟩,⟨2,0x2427d6aee6eb9338ff5ea,0x110021001111,[.raw 2 0x35fdf55 16 0x13002060203060134012f012e020c08]⟩,⟨2,0x2e4452e12e93c856f140,0x1000120111100,[.raw 2 0x1fdf55f 12 0x12f012e012b020c08012c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6876.length) := [(0x2bc4d65e84a079c52926b8,1,14),(0x1e28d5dd4f56c45816410,1,17),(0x76c68e083ed67b321ff1d0,2,12),(0x5eb84c49b9418bffa0edc,2,39),(0x36a2d8d0d84b1fffd09380,3,13),(0x432032abcd4456ed193380,3,26),(0x1ca3525f84da026bba91d4,3,33),(0x70e6b7395ff84fc81203a,3,38),(0x1e0487dab0f77f98b3f9ee,3,46),(0x4f831de954a1500d26a458,3,50),(0x7714508dd6d001bb3fa494,4,53),(0xb79870f94ad7e31d7a98,6,24),(0x46712917ba7bce77126b4,6,52),(0x8917ce62fd376a07492d48,10,36),(0x610fd3ece9ea83db53d364,10,47),(0x730400a3534f1a09a16e3c,10,51),(0x714133dc5cbe0cc95cb38c,10,53),(0x1353ef65193683d1675718,12,24),(0x512b6dbe833915977c8,12,26),(0xbf43fbe4cceec9e0f0d1c,12,43),(0x6536ada6807447ac7d7d2c,12,46),(0x3a36b1640712e5c19ecc84,12,48),(0x27c18ef4aa50a80693522c,12,51),(0x1f73996eb602080dae866c,12,53),(0x750a6ec2b0b4901f06b88,13,46),(0x9704eb4576561679a7390,13,51),(0xe5ff526d980f6eba22a8,14,20),(0x2bee68ae0b5b0426200,14,39),(0x17da7db62bd171219ac0d0,14,46),(0xfadd306028a442060e460,14,48),(0x6cc6942dfffdec45dc828,16,46),(0x1409da1397d9ffdac75f2c,18,46),(0x663e3dc87f734712f7a20,22,35),(0x516ba3bfd396d923fe9c,22,39),(0x1a3dab023c9cd6e8fe2804,22,53),(0x20395be7eae145be51c9b8,24,35),(0x338134f5d3ad5660073f98,24,36),(0x516ba3bfd396d923fe9c,24,39),(0x573f5baa3f269e6d06014,24,46),(0x1b8d280703ed1a193d0350,24,53),(0xea6696a326dfbdbdfe990,26,46),(0x2b68ba64e98d5ef84a5688,29,36),(0x1039257c02a20724bcd08,29,39),(0x33abbba132e39f9e2829f0,29,46),(0x114e3cf0d9e6196dc0f82c,29,50),(0x1258118d1ca3f9e39f2e5e,32,53),(0x163871feb81315a1963048,33,35),(0xf981690f60d4dc812c84,33,39),(0x2305e6f0ad82707b3e5e,33,40),(0x219d6bcf21e07603b57dc,33,47),(0x15099a582e106313b67216,33,50),(0x897a9d8c0f7c7eb7a5966,33,53),(0x223db7a66ab190df9384c0,35,49),(0xe39e90cff2cc462635f70,36,52),(0x162d19bca7ac37d4eb40,40,48),(0x295723558cfc1ff1023f26,43,43),(0x13e199bab2215642d35495,43,49),(0x23f12d2af804fa1c69750,45,48),(0x2e1d9703bd53eb1c253fba,46,48),(0x18686647de063a4cc8bd94,46,51),(0xb53da12bc385a029d9fc6,46,52),(0x109a97e3d80b464a7d43ae,46,53),(0x179ecee50cd06df2cbd944,47,48),(0x322024adff3709040f821,48,48),(0xd1c1c6eef156b96d65b72,48,50),(0xc81388ce321a7ad074070,48,53),(0x27fc698c9eb2005868cb1c,51,52)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x72214edbf5f16301ef60,![0,0,3,0,-1,0,0,1,0,-2,1,-2,4]),(0x880da5391084df7b7a5e4,![3,3,0,0,-3,-4,0,0,-1,-1,3,4,1]),(0xc3e07135b8da11565c8,![14,14,36,0,-27,36,25,-23,-40,18,-32,1,-19]),(0x5c9b0b1ee5e655a2c18,![11,11,4,0,28,11,-27,-24,2,-29,-40,27,35])]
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
theorem conclusion : AffineWireTree.Solves t6876 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6876

namespace W113Vega13.C00.N6882
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6882
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6882.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 27 → CachedRows.Data := ![⟨2,0xdbe23a2625f5a99e723a6c,0x1001010100120,[.raw 2 0x1f777df 23 0x1330205360a34052d052b0a240421061d0a0a28031913]⟩,⟨2,0x2999ec0158f9fc49320bd76,0x1001010101120,[.raw 2 0x1f7775f 21 0x1320205360a340531052d0a240421061d0a0a1911]⟩,⟨2,0x20e03631bcd9f5ff8955e3c,0x1001010200110,[.raw 2 0x1f77fd7 23 0x1330205360f340a2f0a2d0a2206210420061c04121e13]⟩,⟨2,0x30ce67d9b65100075775278,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b020134020904]⟩,⟨2,0x86b9e11184423796be1dd4,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x413a4d4fbfb6818bbf796ac,0x110020000111,[.raw 2 0x35fffd5 22 0x130023236192e01280227022614181e170a0d019611]⟩,⟨2,0x5096217416fc0f90e59816,0x100100210100,[.raw 2 0x37dfddf 35 0x1310201963701af364b34192e322c0728032764230a1c5a16141201fa06640302c51b]⟩,⟨2,0x144b046fcb27cffcb51e8,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,0x7f630f31aa01dfa3fc644c,0x211011001011,[.raw 2 0x3d75f75 10 0x12c0203040131020c04]⟩,⟨2,0x1c0513045f01e1bb17e3ba,0x1011011201011,[.raw 2 0x1d75f75 35 0x1963701af364b34192e322c0728032764230a1c5a16141201fa06640302c51b013102]⟩,⟨2,0x140454b94017675ac4d0918,0x110010000121,[.raw 2 0x35f7fdd 10 0x130020136020c020906]⟩,⟨2,0x6ef498e8f8d320ff1d38c4,0x100100110200,[.raw 2 0x37df5ff 10 0x1310201370206020306]⟩,⟨2,0x173a512f5a440624cc49cfc,0x1011010001211,[.raw 2 0x1d77f75 10 0x1370203040131020604]⟩,⟨2,0xae74bc19f739b426cea70c,0x111021000011,[.raw 2 0x357dff5 12 0x12c02012f012e012b020c08]⟩,⟨2,0x517bca8a1bd8813908e960,0x10120101100,[.raw 2 0x3ddf75f 27 0x12f020a34053205300f2e052c0a2b021d021802120211020d1417]⟩,⟨2,0x273256b2444ad302c4284c,0x1001010110002,[.raw 2 0x1f775ff 8 0x12d020135020304]⟩,⟨2,0x79541ea088ed75ab71d72e,0x110101001112,[.raw 2 0x35ddf57 8 0x135020304012d02]⟩,⟨2,0xd57ab819075fa2fcc8995c,0x1001010210001,[.raw 2 0x1f77dfd 25 0x12d020a360f35052b0127142304210220021c021602102315]⟩,⟨2,0xbb2441afe473f933760d80,0x100100120100,[.raw 2 0x37df7df 10 0x13102012e020a020306]⟩,⟨2,0x2ccc315da6e97de8338622,0x100100121100,[.raw 2 0x37df75f 8 0x12b02012e020a04]⟩,⟨2,0x2a4b3a2acd3d48bc90d640,0x110101010021,[.raw 2 0x35dddfd 21 0x5360a340531052d0a240421061d0a0a1911013202]⟩,⟨2,0x144e2591511aa6a88d8fdc,0x1101021010011,[.raw 2 0x177ddf5 27 0xa34053205300f2e052c0a2b021d021802120211020d1417012f02]⟩,⟨2,0x4b6417fa6e36c64dc813c2,0x110101211001,[.raw 2 0x35ddd7d 23 0x5360f340a2f0a2d0a2206210420061c04121e13013302]⟩,⟨2,0x250e271cce4da04110d168,0x110101210001,[.raw 2 0x35dddfd 23 0x5360f350f340a2f192d0a220a20061d04121e13013202]⟩,⟨2,0x62220e1c6997e34fa292c4,0x1210011000011,[.raw 2 0x1df5ff5 8 0x13402012b020904]⟩,⟨2,0x1faa8561cab9321dcb9ef2,0x110101201110,[.raw 2 0x35ddf57 25 0xa360f35052b0127142304210220021c021602102315012d02]⟩,⟨2,0x1487278a42a55bf7ca2f528,0x101021010011,[.raw 2 0x377ddf5 12 0x12e012c012b06012f020c04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6882.length) := [(0x109d861b82837d0a36a4728,3,40),(0xcb5bd0b40d103199856fc6,6,39),(0x1edb6ea1b5bc9b3da9a2040,12,17),(0x3e3aa6cb0281a9f2f452378,12,24),(0x5dcb174c7ef1b9f88c67c8c,12,26),(0x79469c28e08f37a41882e4,12,42),(0x2277c6cb23a753685a309d2,13,46),(0x8126f7d9c0287040f44c7e,13,48),(0x41bb0e67965654875488d8a,14,52),(0x123966ffa715ab2d0befe0,15,18),(0xa41c36a4faa38f21134ee0,16,17),(0x2a0fa4170a1d4fcc40b6328,16,33),(0x42b919d2c12a604be6f0288,16,43),(0x6821e2d094496fa503c7474,16,55),(0x203814023a5ddc4b2451fc,17,17),(0x371ccc2fe50de709f00129c,17,52),(0xf1c623b8829a675a00d0e8,17,54),(0x144874b71d432f63499c58,18,18),(0x15c35e74ea12a7b65df8214,18,32),(0x415bd1c023d11fff2aeeed6,19,49),(0x18049bed5b929d1623e9768,20,24),(0xf94314e112ba35ee1a4ff4,20,31),(0x1aa0f3c2c947429f99fce74,21,24),(0x1558d777eb889a20184f2aa,21,47),(0x116e76ee1c437101f64bda4,21,51),(0x9a66dafffd924fdc905fc98,21,54),(0xd92e8d5eb687e1ae6206fc,22,24),(0x3ccbaff1ec5c62519bba4d6,22,45),(0x1a78fe8f8bf91057d98446c,22,50),(0x24a494a8f31d29b48c52612,22,51),(0x7c1b5ac15a3bc4b1c37672,23,40),(0x8af40e21a4b332fa0545d4c,23,54),(0xb0f0c9b99d66f940f030f58,23,55),(0xb7a116bd22412a375936a7e,24,54),(0x1ed9280340b1e605c653152,26,52),(0xe63dcc0c9fc280122bb8c0,27,52),(0x285840968ea43f66a37fa,28,40),(0x117a636c1d2a771fc19fba,28,54),(0x2eae807053faabf1fbcb6f0,29,29),(0x17763031d916d98d9d2bf78,29,31),(0x90a5edf662a113f78293bb4,29,46),(0x2a54f6b2493aeb70dbc1f14,31,55),(0x13d4e9f62db9a06c3de2ff0,32,32),(0x17eeaf92df0e022dc88524,32,40),(0x2119790d37a7a0c84aee8e2,32,47),(0x2ab67b09f464de942da938a,32,49),(0xa60f8ab26cda6c600518608,33,52),(0x93876ab4f5e8f33078d1ff,38,53),(0x72dae2fad46ce26f8e28df,38,54),(0x1b6f502a60bcc7e18bc41b,39,48),(0x37e97fed1dbf900aa2b4cf,39,50),(0x517e54ca3b54c2fa953922,39,53),(0x4109bab94710549e8282c4,39,54),(0x9a930acd8609f314eeadd4,39,55),(0x389d588f21e38d69e6bf2,40,40),(0x61622f08f1cb6a2bb16b80,40,45),(0x22afd81c1b87cbbd723da8,40,47),(0x1320a9fa71ccb1993d42146,40,55),(0x144ce145c5405654af4a32,41,49),(0x81e17b5c13174879c757f0,41,55),(0x1f07bc328b3208a9313a5b,42,54),(0x805cb43f0adba3281fdfa6,42,55),(0x1aa5e5961026febe60adb7a,44,44),(0x7809e0235802fa7220e450d,47,47),(0x3a7ff365d993f3e4be765a8,51,51)]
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
theorem conclusion : AffineWireTree.Solves t6882 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6882

namespace W113Vega13.C00.N6883
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6883
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6883.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0x2a9bcc35dd4638,0x1001010100120,[.raw 2 0x1f777df 23 0x1330205360a34052d052b0a240421061d0a0a28031913]⟩,⟨2,0x1af0394a441b08a,0x1001010101120,[.raw 2 0x1f7775f 21 0x1320205360a340531052d0a240421061d0a0a1911]⟩,⟨2,0x10d983531dd726c,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b020134020904]⟩,⟨2,0xa68031093acbf2,0x210010000111,[.raw 2 0x3df7fd5 10 0x130020137020c020906]⟩,⟨2,0x37905f19054d82,0x110101001112,[.raw 2 0x35ddf57 8 0x135020304012d02]⟩,⟨2,0x518f0d356de124,0x1210010000111,[.raw 2 0x1df7fd5 10 0x130020c040137020904]⟩,⟨2,0x8663ff69da9524,0x1011010200110,[.raw 2 0x1d77fd7 10 0x133020a040137020004]⟩,⟨2,0x25238ea473ed92,0x1211010000111,[.raw 2 0x1d77fd5 10 0x130020c020906013702]⟩,⟨2,0x31a92445209dee,0x1001010200111,[.raw 2 0x1f77fd5 12 0x1350132012d060137020a04]⟩,⟨2,0x83f96486664ad4,0x1011010200111,[.raw 2 0x1d77fd5 19 0x5350533052d021d04160215020f0f0f013702]⟩,⟨2,0x45f4170af5e70c,0x110101011021,[.raw 2 0x35ddd7d 23 0x5360a34052d052b0a240421061d0a0a28031913013302]⟩,⟨2,0x13a35cc45d5204e,0x110101010021,[.raw 2 0x35dddfd 21 0x5360a340531052d0a240421061d0a0a1911013202]⟩,⟨2,0x33948cee4cb09e,0x1120111100,[.raw 2 0x3f5f55f 12 0x12f012e012b020908013402]⟩,⟨2,0xf5d1c17fa252bc,0x111021000011,[.raw 2 0x357dff5 12 0x12c02012f012e012b020c08]⟩,⟨2,0x820c1be7bd7a8a,0x1000120111100,[.raw 2 0x1fdf55f 12 0x12f012e012b020c08012c02]⟩,⟨2,0x14ad92fd7233f8,0x1110021000011,[.raw 2 0x15fdff5 12 0x13402012f012e012b020908]⟩,⟨2,0x6e29f0617be968,0x1001010111002,[.raw 2 0x1f7757f 8 0x12d020304013502]⟩,⟨2,0x148030bec2bb9a,0x100101211001,[.raw 2 0x37ddd7d 10 0x1370200040133020a04]⟩,⟨2,0x11940d5c730188,0x1001010110002,[.raw 2 0x1f775ff 8 0x12d020135020304]⟩,⟨2,0x1daa51e268439a,0x1101021010011,[.raw 2 0x177ddf5 27 0xa34053205300f2e052c0a2b021d021802120211020d1417012f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6883.length) := [(0x20ccae64e58ef7c,0,48),(0x6959c8dd091c800,2,51),(0x415baf337984fbe,2,54),(0x73e6589ca800b0c,3,17),(0x3129ff627316a28,3,18),(0x373fa5e779cd1e,3,40),(0xef95d166bccd30,10,23),(0x647fa08c29b59ac,10,47),(0x1f344d403f836bd2,10,53),(0x8f1adc16ecc3058,12,24),(0x2c15a4c91acec4c,12,26),(0x71114819d06edfc,12,33),(0x8bd4381278e65d2,12,48),(0x1b534e36845b0d2,13,45),(0x5f15f8746e4a5c,14,31),(0x5a0cb0a8478582,14,44),(0x32c621625e963d6,14,47),(0x22b9df718b5fcae,14,48),(0x15bd18412eaca76,14,50),(0x75137afc0082f14,14,52),(0x37346f506da7740,14,54),(0x26e075d6dfa7bce,14,55),(0x19b2217851cd594,17,45),(0x4421644e23df1c,18,24),(0xd42349c7d856f4,18,32),(0x1425e06103933cc,18,45),(0x186a2a108dc974e,18,46),(0xb251e0203fe9fe,18,48),(0x2307f1aeb759930,22,24),(0x147a8fdee247a92,22,46),(0x3c063a18772fcd6,22,50),(0x14e88fa99b9b740,22,51),(0x615b5e5dea38d66,22,52),(0x8b2807f310feb8,24,32),(0xcbd0022a081704,24,34),(0x1d25bea2da4c530,24,36),(0x4ef933b691058c,24,45),(0x4ae77e479a272c6,24,47),(0x23e4d93bb0b5a18,24,49),(0x59e67c8bf7987f2,24,52),(0x31c8bad39acf7f6,24,53),(0x4d701b8771a1406,24,54),(0x887f3af7282c50,29,29),(0x96744a54525ba8,29,45),(0x3a1f87a48b20e84,29,46),(0x3bc58ccf220d262,29,47),(0xd4851eceeb798,29,53),(0x6c76ae732bfa020,32,36),(0x755fe01da0d7f0,32,47),(0x68432b858b94b0,32,50),(0xc0afbf2a90ccfc,32,51),(0xa60ac4c556d4a8,32,53),(0x73583d0587cd42,32,54),(0x1f386f56d763f5c,33,43),(0x12f58bc3916d9a,33,47),(0x151ebaca5fd8870,33,49),(0x5b1518a0d809946,33,52),(0x3138212186424f,40,45),(0x10c646f1e5b398a,43,45),(0x35ffaa4c94b9b6b,45,45),(0x33668c685e8b942,45,50),(0x162de690c77278b,45,51),(0x450abd25d377b0e,46,53),(0x24bd7de4e3f81a1,47,48),(0x15a5a971a9c5579,47,51),(0x31138632d5332f7,48,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x9a0786ae87704,![3,9,-10,-40,8,-26,22,-16,14,21,-10,22,16]),(0x382d7eec68774,![18,6,-11,1,34,-40,-16,22,22,-15,12,-16,-4])]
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
theorem conclusion : AffineWireTree.Solves t6883 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6883

namespace W113Vega13.C00.N6884
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6884
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6884.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x42748,0x1001010200110,[.raw 2 0x1f77fd7 21 0x133020534052d14240a2302210220061c0a031411]⟩,⟨2,97114,0x1001010201110,[.raw 2 0x1f77f57 23 0x1320205350534052f0a2d0a240a230420041d02120f13]⟩,⟨2,11100,0x1001010110002,[.raw 2 0x1f775ff 8 0x12d020135020304]⟩,⟨2,21531,0x1001010111002,[.raw 2 0x1f7757f 8 0x12d020304013502]⟩,⟨2,0x2575a,0x200100111100,[.raw 2 0x3fdf55f 30 0x12b024b367d3419324b2e192c012804273223281d0a160a12320301fa19]⟩,⟨2,24226,0x200100110100,[.raw 2 0x3fdf5df 31 0x131024b367d3419324b2e192c012804273223281d0a160a1204a60301fa19]⟩,⟨2,15876,0x10120101100,[.raw 2 0x3ddf75f 27 0x12f0205360a3405321430412e052c282b0127021d0a120a0d4117]⟩,⟨2,48638,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,11432,0x211011001011,[.raw 2 0x3d75f75 10 0x12c0203040131020c04]⟩,⟨2,0x19420,0x1211011000011,[.raw 2 0x1d75ff5 30 0x4b367d3419324b2e192c012804273223281d0a160a12320301fa19012b02]⟩,⟨2,3115,0x1200100110100,[.raw 2 0x1fdf5df 10 0x131020c04012c020304]⟩,⟨2,60674,0x110101000112,[.raw 2 0x35ddfd7 8 0x13502012d020304]⟩,⟨2,91394,0x110101001112,[.raw 2 0x35ddf57 8 0x135020304012d02]⟩,⟨2,85808,0x1101021010011,[.raw 2 0x177ddf5 27 0x5360a3405321430412e052c282b0127021d0a120a0d4117012f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6884.length) := [(1334,0,0),(4418,0,1),(3734,0,2),(3524,0,3),(3302,0,4),(3011,0,5),(3192,0,6),(3783,0,7),(3138,0,8),(3721,0,9),(3270,0,10),(3836,0,11),(3294,0,12),(994,1,1),(3014,1,2),(3464,1,3),(3851,1,4),(4151,1,5),(3981,1,6),(3290,1,7),(3421,1,8),(3347,1,9),(3653,1,10),(3261,1,11),(3490,1,12),(1253,2,2),(3408,2,3),(3417,2,4),(3633,2,5),(3810,2,6),(4067,2,7),(2515,2,8),(4407,2,9),(3647,2,10),(3680,2,11),(2770,2,12),(0x3502c,2,52),(1744,3,3),(3472,3,4),(3529,3,5),(3525,3,6),(3500,3,7),(3492,3,8),(3557,3,9),(3522,3,10),(3501,3,11),(3510,3,12),(0x39094,3,23),(0x75dd2,3,31),(0x3a293,3,46),(0x389df2,3,54),(1661,4,4),(3367,4,5),(3393,4,6),(3773,4,7),(2980,4,8),(3819,4,9),(3441,4,10),(3621,4,11),(3264,4,12),(1576,5,5),(3244,5,6),(3621,5,7),(3377,5,8),(3644,5,9),(3411,5,10),(3718,5,11),(3431,5,12),(1661,6,6),(3432,6,7),(3790,6,8),(3314,6,9),(3429,6,10),(3486,6,11),(3567,6,12),(0xa4683,6,29),(0xcb919,6,36),(1410,7,7),(4493,7,8),(2610,7,9),(3455,7,10),(3160,7,11),(4162,7,12),(1229,8,8),(4721,8,9),(3675,8,10),(3795,8,11),(2348,8,12),(1173,9,9),(3443,9,10),(3107,9,11),(4443,9,12),(0x6368a,9,52),(1751,10,10),(3503,10,11),(3564,10,12),(0x442ed,10,47),(1637,11,11),(3837,11,12),(1338,12,12),(25299,12,18),(0x910b2,12,31),(0x710ac,12,43),(0x3c039,12,48),(0xf013a,12,50),(21267,12,54),(24925,17,22),(0x93a9c,17,36),(0x3a92d,18,32),(0x1e6ff,18,46),(16766,20,47),(0x40a67,22,24),(2371,22,38),(5304,22,43),(63534,22,49),(0x5b229,22,52),(28893,22,54),(68663,23,29),(0x2cc0a,24,45),(0x74db5,24,52),(52713,25,54),(6459,29,38),(10241,29,39),(4023,29,40),(0x11b407,29,46),(0x39290,29,47),(62810,29,52),(0xbca30,29,54),(0xc0b5e,32,36),(99118,32,48),(71862,32,52),(16872,32,53),(18327,33,43),(0x363f3,33,47),(0x48d61,33,52),(95749,33,53),(0x671b7,34,46),(0xc3a59,35,54),(0x12de54,36,46),(0x310bf0,36,54),(22319,39,46),(451,39,53),(11288,40,45),(9523,40,46),(0x569bd,45,45),(0x1c434d,46,50),(0x1e4d13,46,52),(0xe927b,47,47),(0x6ebd5,47,50),(0x90006,47,52),(0x571d0,47,53),(36128,48,50),(0x30169,48,51),(0x9c955,48,53),(0x7f953,49,53),(0x5bf02,50,50),(0x6726f,50,52),(0x10799d,50,53),(0x41aee,50,54),(0x6a332,51,51),(0x1993fc,52,54),(0x6e098,53,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1565,![28,-40,-17,0,3,21,15,-1,-5,1,8,-10,-4]),(0x1fd1b,![0,0,1,0,3,1,0,-1,-4,-3,0,1,0]),(42802,![1,-1,2,0,1,0,0,-3,4,-4,0,-1,3]),(241,![12,-6,25,0,11,5,-3,-27,40,-36,-2,-13,30]),(2406,![11,-40,-14,0,14,6,8,2,-6,4,1,11,-6]),(240,![6,11,2,0,13,5,-16,-5,-40,6,-10,11,10])]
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
theorem conclusion : AffineWireTree.Solves t6884 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6884

namespace W113Vega13.C00.N6886
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6886
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6886.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x26d1e7e3d5962,0x1001010100120,[.raw 2 0x1f777df 19 0x133020535053414240a230421061d1e03140f]⟩,⟨2,0x19125ef9a844,0x1001010200110,[.raw 2 0x1f77fd7 25 0x1330205350a34052f052d1e241423062102200a1c02122315]⟩,⟨2,0x519e8bc880b4,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x1b5cc03f6ab18,0x200100111100,[.raw 2 0x3fdf55f 19 0x12b0205350a34052c021d02140212040e140f]⟩,⟨2,0x286d00c09fb8,0x110101211001,[.raw 2 0x35ddd7d 25 0x5350a34052f052d1e241423062102200a1c02122315013302]⟩,⟨2,0x16bfaffcd8fc6,0x110101011021,[.raw 2 0x35ddd7d 19 0x535053414240a230421061d1e03140f013302]⟩,⟨2,0x2b047562aac2,0x1211011000011,[.raw 2 0x1d75ff5 19 0x5350a34052c021d02140212040e140f012b02]⟩,⟨2,0x67caae2cea7c,0x1001020111000,[.raw 2 0x1f7f57f 33 0x135027d3401e131643001e12f02c52e112a0429042601822101aa1f321b06eb17]⟩,⟨2,0x72f3b14d75e4,0x1001010121000,[.raw 2 0x1f7777f 21 0x135020a31052e0a240821041d0415020f020e1911]⟩,⟨2,0x14a57a4b04218,0x110021000111,[.raw 2 0x35fdfd5 21 0x1300206040a350a24011d011b0118011401120a0f]⟩,⟨2,0x26a20e6687d8,0x1201101110001,[.raw 2 0x1f5d5fd 34 0x2de3101af2e4b2d0a2a072803261e21461d46151e1301f01202de0c06d219013602]⟩,⟨2,0x15a726d539e,0x1001120111000,[.raw 2 0x1f5f57f 21 0xa350a24011d011b0118011401120a0f0130020604]⟩,⟨2,0x4eb4e5970af2,0x210010001110,[.raw 2 0x3df7f57 34 0x1360202de3101af2e4b2d0a2a072803261e21461d46151e1301f01202de0c06d219]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6886.length) := [(0x3c072f43c7780,0,32),(0x8639dab502b20,0,35),(0x38684eade4b28,0,45),(0x11060ecd5a512a,0,53),(0x396c78d29282b8,2,36),(0x3364a7edc0058,2,51),(0x1884fdb9c355c4,2,52),(0x55186204ee470,2,54),(0x1da716bf32540c,3,10),(0xb1fb3c9014580,3,14),(0x2e05ca3b002d8,3,29),(0x909cf643491a8,3,32),(0x285d1d16614e6,3,48),(0xc8c0c17473fb8,3,49),(0x3cdd88d0e4912,3,54),(0x5caf38ed6593c,10,18),(0x50f7d2d00cdc8,12,18),(0x40416037f4308,12,20),(0x1825490014e70,12,22),(0x2876fbeb36a84,12,23),(0x33cb434cbaed0,12,24),(0x42042d961d09c,12,29),(0x70fcd21d66000,12,33),(0x1fc09a2074802,12,50),(0x4969cdf49aea,13,47),(0xe8b000da3444,14,18),(0x54c7456a5c24,14,22),(0x16aa76dc524ac,14,29),(0x43b89615f454,14,36),(0x7163484b72c,14,39),(0x47f3b52699e,14,47),(0x503196ea4feea,14,52),(0x143b7df59b542,14,54),(0x28c0f0459f6e,15,47),(0xb486113a8004,17,29),(0x4d5dddeb8b460,17,36),(0xa72899e45ba6,17,51),(0x143b7df59b542,17,54),(0xff3c66e05924,18,24),(0x318d01e5f5dd4,18,33),(0x18b9d603d3b02,18,45),(0x2f65307e6d310,18,53),(0x1b5576a1be392,20,47),(0x28c0f0459f6e,21,47),(0x11cb18073f0b0,22,47),(0x143b7df59b542,22,49),(0x1ee7b1f37fee4,22,51),(0x7805d8df2c02,22,52),(0xfc5ba2c739e0,23,29),(0xb784d1e75188,24,29),(0x2876fbeb36a84,24,34),(0xb08b00d652a90,24,35),(0x11c3ef6707568,24,36),(0x1fb0257184fe,24,39),(0x129c6c4adfc40,24,47),(0x1bc29638a1cfa,24,53),(0x1503a64e7370a,27,47),(0x14eda857b3af8,29,29),(0xd547d3c73490,29,31),(0x7dca15ca4734,29,33),(0x107d649f2cbe,29,38),(0x65135b55a194,29,46),(0x22d1e4784c12,31,47),(0x54811a11d0920,32,36),(0xd336541684d4,33,47),(0x93d3e36c1c7c,33,49),(0x38bdc6e354b0a,33,54),(0x46dc889103218,36,45),(0x107aec8e2296,38,47),(0xb1e8c3ebdad,40,47),(0x2a9fc0b3af657,45,50)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x2ed4d3bdc6fcc,![1,1,-3,4,2,-4,-1,2,2,-1,1,-1,0]),(0x1ad907e88eb0,![3,0,2,1,-2,-1,3,-1,0,-4,2,3,-1])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 74
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t6886 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6886

namespace W113Vega13.C00.N6887
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6887
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6887.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x1e114bb20952a148,0x1001010100120,[.raw 2 0x1f777df 19 0x133020535053414240a230421061d1e03140f]⟩,⟨2,0x61f1d38c9c76ee8,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x7de753982f11530,0x200100111100,[.raw 2 0x3fdf55f 19 0x12b0205350a34052c021d02140212040e140f]⟩,⟨2,0x6ece53d66932c6c,0x1001010121000,[.raw 2 0x1f7777f 21 0x135020a31052e0a240821041d0415020f020e1911]⟩,⟨2,0x6de8e8ee16f5590,0x1001020111000,[.raw 2 0x1f7f57f 33 0x135027d3401e131643001e12f02c52e112a0429042601822101aa1f321b06eb17]⟩,⟨2,0x7788baf2a7e7206,0x110020000111,[.raw 2 0x35fffd5 30 0x1300201e13501e12e01290e2701c8240a215a20281d3218018c1704bf15]⟩,⟨2,0x5a89ad3f89438e4,0x1001101111002,[.raw 2 0x1f5d57f 8 0x136020304013002]⟩,⟨2,0xdfa238bb8b9a88e,0x110101011021,[.raw 2 0x35ddd7d 19 0x535053414240a230421061d1e03140f013302]⟩,⟨2,0xbeb36ec801c8aa,0x110101211001,[.raw 2 0x35ddd7d 25 0x5350a34052f052d1e241423062102200a1c02122315013302]⟩,⟨2,0x58a73ad2363fe54,0x1211011000011,[.raw 2 0x1d75ff5 19 0x5350a34052c021d02140212040e140f012b02]⟩,⟨2,0xa363131dd3075dc,0x110021000111,[.raw 2 0x35fdfd5 21 0x1300206040a350a24011d011b0118011401120a0f]⟩,⟨2,0x420a6749128322,0x1101001210011,[.raw 2 0x177ddf5 25 0x5350a3414330531052e1e230621061d08120a0c1915012f02]⟩,⟨2,0x8581aca58fb26a,0x1101021010011,[.raw 2 0x177ddf5 25 0x53505341930372e1e2b0127021d0a12020e080d3715012f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6887.length) := [(0x3c0a597f6f503ec4,0,12),(0x3ce6c0c2c761314a,0,53),(0x102b06c6b3091d924,2,36),(0x43d7bf88c5c5e7a4c,3,12),(0x41513ae7be54c20c,3,24),(0xedfbbea711b207a8,3,29),(0xeea7dd5d04caaa00,3,33),(0x35f16c0a8e0c8ce,3,40),(0x1ec243529834085a,3,45),(0x1346d42289ff1816c,3,47),(0x163ed2b36586d2624,3,53),(0x76adb209c86d5abc,12,18),(0x2a99eae575bbc088,12,22),(0x6c51db42e17dc400,12,29),(0xad8cd55cd7ec6b54,12,33),(0x4498e7708e63b280,12,36),(0x502d0e05f08c73c,14,18),(0xb5960b2791f3344,14,22),(0xf74dcfddae21f34,14,29),(0x4f8f25ccd4d89834,14,35),(0x2d5275dfb0f26324,14,36),(0xd2eeee4fc6a242,14,39),(0x11112dd9be214dfe,14,47),(0x3be6987995be3272,14,52),(0x1c6bd9290776b8ee,17,47),(0xdad3b71f5d0e50a,17,49),(0x49707c7596b803d4,17,51),(0x4d142d35444ce28,18,22),(0xef11e1a139e1cd8,18,32),(0x11dc3cbf04efaa74,18,33),(0x244b91cc9c0cf14c,18,45),(0x3e8ec0c10590a7a,18,48),(0x3ef9b1eb8e1e7b2,18,53),(0x232e0791e91d460a,20,47),(0x448927df597a066,20,54),(0x466f7c1537fb292,22,45),(0x171194d6bec07ffe,22,47),(0x13ed121e946b1a0,22,48),(0x3a4e1d9f00e877b4,22,49),(0x4a6d9045056279a0,22,51),(0x321a251039f3412e,22,52),(0x44d19b6c8b46845e,22,53),(0x1e1a1f1571f7e9ac,24,29),(0x1f8637881474b034,24,35),(0x4a1dc389748cd178,24,36),(0x54a7d7dcb7cbf4e,24,47),(0x64c427fbc17fe47e,24,52),(0x577abde14c522e1c,24,53),(0x126013d0d9ec0058,29,29),(0xd100da641025f68,29,31),(0x1bbded3230bb108,29,33),(0xf646790e46fd8a,29,40),(0x1d499991262535de,29,46),(0x6706e51d8bc5d04,29,47),(0x1ce32d8b10542ffe,29,54),(0xcc8f24d03d1ecb0,32,36),(0x851565d14858e52,32,48),(0x1a14f3d07496b1aa,32,49),(0x2c7c398fcf09c7c,32,51),(0xa2579d036468ce6,32,54),(0x29e887abd6512cc,33,33),(0x3c5cfaed4bdce0c,33,36),(0x1f16b301657ccac8,33,47),(0x653f35497191cdc,34,54),(0x2fa350754525a1a6,35,54),(0x7057af013e2b01fe,36,53),(0x10bed42def1764f,39,54),(0x38a9b4918a123dad,47,47),(0x291ee189a1e8faef,47,50),(0x8c025caefcedaf26,47,54),(0x1121fa000b397843,49,49),(0x1456b1e47592ffd8,49,51),(0x735e3555b7960ac3,51,54),(0x61fbee88f6d95163,53,54),(0x3e3a905f08333068,54,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x4c7d463fa3c5740,![2,0,-3,1,-2,0,1,1,-1,4,1,0,-4]),(0x9be1662dde178,![16,-4,14,14,-3,-15,40,-6,14,-20,13,-1,-1])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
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
theorem conclusion : AffineWireTree.Solves t6887 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6887

namespace W113Vega13.C00.N6894
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6894
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6894.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x13002938cf54f961c00,0x100100121100,[.raw 2 0x37df75f 8 0x12b02012e020a04]⟩,⟨2,0xc551ac88f47920983c,0x11011000211,[.raw 2 0x3d75ff5 10 0x139020604012b020c04]⟩,⟨2,0x11178cf30108731d798,0x11010000211,[.raw 2 0x3d77ff5 10 0x13902012b020c020606]⟩,⟨2,0x130bdd14c165a0f628e,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13702012b020604]⟩,⟨2,0x11bc1bea7e62f12f0c0,0x1001010100120,[.raw 2 0x1f777df 10 0x1330201380224020a06]⟩,⟨2,0x173257a57e8fb6831b6,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x328f6353627504ee58,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x26229910a02b4e59284,0x10120101100,[.raw 2 0x3ddf75f 28 0x12f024b364b314b307d2e022803270a1f0a190a180a12140d01af17]⟩,⟨2,0x89f0b3ae6220f98904,0x110101011021,[.raw 2 0x35ddd7d 10 0x1380224020a06013302]⟩,⟨2,0xdefda753cc91d949a6,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,0x2b72cb4c333cc7eae6,0x1101111200,[.raw 2 0x3f5d57f 10 0x1340206040130020c04]⟩,⟨2,0x23e198308963fc6eca,0x1001101111200,[.raw 2 0x1f5d57f 10 0x134020c020606013002]⟩,⟨2,0x9c89af072ba3aea1d6,0x10010201110,[.raw 2 0x3df7f57 33 0x13a0201af3101af2e01fa2d112a03291e214620461d01f0121e1102de0c06d217]⟩,⟨2,0x12397614c0348119478,0x110010000211,[.raw 2 0x35f7ff5 10 0x130020134020c020606]⟩,⟨2,0x8dc4ce0be90f01bfce,0x1110010000211,[.raw 2 0x15f7ff5 10 0x130020c040134020604]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6894.length) := [(0x1910b46fd7b34d2456,3,38),(0xc1117e7783b7ca5950,3,40),(0x231bcc440fe6e0ac67c,6,25),(0x14cc962622676e9d69e,6,39),(0x586d743167f8849164,12,38),(0x3ba71bd6fb767da5d1a,13,54),(0x3c2bb4a61e1b77cb7dc,13,56),(0x1fac39175c110f55828,14,58),(0x9944bd94f86b4e8b424,15,36),(0x1950771c0c84f11a3c2,15,54),(0x2a3fe0c8035c97e718a,18,45),(0x5bc1dc63b012860743a,18,53),(0xb0b2b32820e9ec970a,18,57),(0x11a5cded4e78687f52,19,45),(0x285b6fc0c447ab608ae,20,46),(0x7c8ebc699ab899fc94,20,47),(0xb6f00fd9f1437d2d58,21,53),(0x236af1a51d03f2040aa0,22,36),(0x1016a6168f380e66612,22,45),(0x25e35b38ea90a8b5138,22,48),(0x59220cf310f3206b068,22,50),(0x47f22549c2f44cefa22,22,55),(0x97427758d5cbcedcd6a,22,56),(0x1947ae009c83672031e,22,57),(0x184b1eac7c22c5de20,23,23),(0xe75a9ab1128d56e9a,23,46),(0xd612fa35835c137f9c,23,47),(0x8bf8e29e660b7be1f8,24,29),(0x1a310b367dc281be890,24,52),(0x96fc8a78cb100ceb89c,24,58),(0x3f4fcbffa8831d78d72,25,46),(0xde0d330b6481bc293c,25,47),(0x164512fc1416911d54e,25,53),(0xbeb62c751c15975fac,26,36),(0x1f2d8f96affd34fc644,26,58),(0xcea352fd22d26721434,29,36),(0x148d075b780c2d824a,29,40),(0x5a186d419c78b9eb498,29,46),(0x95a7ead8e438681a384,29,47),(0x225521bc61017aece0,29,48),(0x89ad551a592bdeb4154,29,56),(0x1639a8340eca9330b4,29,57),(0xa5482546d3243c654e,31,54),(0x161b7962e5e2069b5a6,31,58),(0x209bf19bf390003f0,32,38),(0x1b413dfa35f62de452,32,40),(0x19915cdfd1366ea40b2,32,46),(0x8177e9e5950a1dafbce,32,58),(0xd6430e18e597226914c,33,36),(0x1268cbeb331eaf339ae,33,54),(0x64e894eaff941abc4,33,56),(0x154cfa6af5a3a71e282,36,38),(0x3393d9a69ff2a22ac2,36,42),(0x762b3031d24d6e3363,38,54),(0xa6bcef6480e3a2aa73,39,52),(0x89bfb235357d1692,39,56),(0x2405acad79e1c26f62,39,57),(0x20c2e24b54fe458fd,40,40),(0xa10823094e62d489cf,40,46),(0xf325e5060e0b6c7825,40,47),(0x597460033402a318f,40,52),(0x11504b0693f7c1273da,40,55),(0xad2142ed14eb1506d1,40,56),(0x59293fd1caa1e48897,41,47),(0xd9c55beb13ffe2d32f7,44,55),(0xc79c77ac9a2026578e1,44,57),(0x56ff4f4101e742e1e85,45,45),(0x7a3fbc8829c5d9c505e,46,58),(0x6e21db4d4aa785956a2,48,58),(0x237c4b21e07e1b3585,49,49),(0x1f227aa4fd7ef3cd359,51,51),(0x29d40e95c2397821a41,52,53),(0x3140378a9a9958fcae3,54,56),(0x5287c686c6af7703169,55,57),(0x5d116d44881706b31da,57,57),(0x267599677f7a1ff0dd8,58,58)]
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
theorem conclusion : AffineWireTree.Solves t6894 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6894

namespace W113Vega13.C00.N6895
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6895
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6895.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,30438,0x100100110200,[.raw 2 0x37df5ff 12 0x1310201370136012f020608]⟩,⟨2,5184,0x1100100110200,[.raw 2 0x17df5ff 14 0x131020c0401380137012f020608]⟩,⟨2,89928,0x100100121100,[.raw 2 0x37df75f 8 0x12b02012e020a04]⟩,⟨2,68125,0x11011001211,[.raw 2 0x3d75f75 14 0x1380137012f0206080131020c04]⟩,⟨2,1272,0x1011011001211,[.raw 2 0x1d75f75 12 0x1370136012f020608013102]⟩,⟨2,25860,0x1010100120,[.raw 2 0x3f777df 10 0x1350201360224020a06]⟩,⟨2,0x39819,0x1001010100120,[.raw 2 0x1f777df 10 0x1330201380224020a06]⟩,⟨2,77690,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,15576,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,37474,0x110101011021,[.raw 2 0x35ddd7d 10 0x1380224020a06013302]⟩,⟨2,20318,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,0x2f196,0x10120101100,[.raw 2 0x3ddf75f 32 0x12f024b3a03a93602de3102de3003db2e0b280e273c1f5a193c185a0d06d217]⟩,⟨2,27890,0x101201010011,[.raw 2 0x377ddf5 27 0x143a193814350531052e1e24061f0e1d041806134115012f020c04]⟩,⟨2,5023,0x1101021010011,[.raw 2 0x177ddf5 32 0x4b3a03a93602de3102de3003db2e0b280e273c1f5a193c185a0d06d217012f02]⟩,⟨2,18036,0x1110101210001,[.raw 2 0x15dddfd 19 0x13a02240223020a08013801350132012f0209]⟩,⟨2,13249,0x11010001211,[.raw 2 0x3d77f75 14 0x1380137012f060131020c020606]⟩,⟨2,23209,0x1001101111200,[.raw 2 0x1f5d57f 10 0x134020c020606013002]⟩,⟨2,36610,0x110010000211,[.raw 2 0x35f7ff5 10 0x130020134020c020606]⟩,⟨2,75655,0x1110010000211,[.raw 2 0x15f7ff5 10 0x130020c040134020604]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6895.length) := [(7208,0,0),(16723,0,1),(16139,0,2),(16069,0,3),(16204,0,4),(15230,0,5),(17544,0,6),(16287,0,7),(15981,0,8),(15929,0,9),(17425,0,10),(16356,0,11),(16073,0,12),(7696,1,1),(15744,1,2),(16026,1,3),(16575,1,4),(15599,1,5),(15049,1,6),(16194,1,7),(16001,1,8),(16039,1,9),(16302,1,10),(16259,1,11),(16038,1,12),(0x120d32,1,58),(7782,2,2),(16045,2,3),(15971,2,4),(15400,2,5),(15651,2,6),(16150,2,7),(16604,2,8),(16581,2,9),(16554,2,10),(16183,2,11),(16066,2,12),(0x26ab33,2,35),(8015,3,3),(16072,3,4),(16030,3,5),(16071,3,6),(16063,3,7),(16028,3,8),(16093,3,9),(0x5d571,3,10),(16030,3,11),(16055,3,12),(0xc5c47,3,15),(0x1e346,3,16),(7290,4,4),(16978,4,5),(16276,4,6),(15527,4,7),(17009,4,8),(16909,4,9),(14775,4,10),(15520,4,11),(16087,4,12),(7982,5,5),(15154,5,6),(15855,5,7),(16845,5,8),(16897,5,9),(15597,5,10),(15768,5,11),(16065,5,12),(7356,6,6),(16407,6,7),(15995,6,8),(15963,6,9),(16841,6,10),(16484,6,11),(16049,6,12),(60356,6,39),(8072,7,7),(16054,7,8),(16034,7,9),(16430,7,10),(16161,7,11),(16052,7,12),(7524,8,8),(15123,8,9),(15350,8,10),(15990,8,11),(16041,8,12),(7562,9,9),(15372,9,10),(16008,9,11),(16053,9,12),(8554,10,10),(16473,10,11),(15998,10,12),(0x1c734e,10,58),(8062,11,11),(15991,11,12),(8016,12,12),(57007,13,54),(0x2aca4,13,56),(0xa9f78,14,36),(0x21b0f,14,56),(76659,15,54),(66973,15,56),(1417,16,36),(0x456ec,16,47),(0x2ff87,17,36),(93808,18,46),(66376,20,54),(0x7f1b3,22,46),(0x77397,22,47),(72410,22,48),(0x119086,24,36),(0x4ce3b,25,46),(0x75879,25,47),(0x559fa,28,47),(71092,28,56),(0x61917,29,46),(0x4f538,29,47),(0x31d0e,29,56),(65144,29,58),(0xaba5f,32,36),(0x4823b,32,47),(74357,32,56),(0xca54f,33,36),(61443,33,47),(0x30e70,33,56),(0x112239,35,35),(0x780a0,35,43),(28861,35,45),(0xc11c7,35,46),(0x7e72a,35,47),(0x117397,35,48),(0x11b143,35,50),(0x3daec8,35,51),(0x3b8ee6,35,58),(15716,36,39),(0xc9d7a,36,48),(0x150173,36,49),(0x17b55d,36,51),(0x2e23e9,36,55),(15170,39,46),(27693,39,52),(32089,39,55),(11468,39,57),(6850,39,58),(46985,40,46),(28353,40,52),(11511,40,57),(6702,41,47),(0x95cee,44,57),(0xe4fc3,48,55),(0x2b917,51,51),(0xd70c0,51,52),(0x5a751,52,53),(0x68b94,54,55),(0x6be40,54,56),(0x35e0e,54,57),(95802,55,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(682,![40,2,10,0,-29,21,-4,-4,-7,-7,-22,-4,0]),(623,![5,-10,17,0,39,11,-8,7,-40,-40,-2,7,0]),(1039,![20,2,5,0,-20,-25,17,13,-12,-12,40,14,0]),(658,![26,-26,-16,0,12,-16,-40,3,9,9,6,5,0])]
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
theorem conclusion : AffineWireTree.Solves t6895 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6895

namespace W113Vega13.C00.N6896
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6896
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6896.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,57057,0x100100111200,[.raw 2 0x37df57f 8 0x12b020137020604]⟩,⟨2,78688,0x11010200110,[.raw 2 0x3d77fd7 10 0x135020a040139020004]⟩,⟨2,0x1bf40,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,93602,0x100100121100,[.raw 2 0x37df75f 8 0x12b02012e020a04]⟩,⟨2,0x32722,0x1001010100120,[.raw 2 0x1f777df 10 0x1330201380224020a06]⟩,⟨2,42505,0x10110102100,[.raw 2 0x3dd77df 6 0x12f02013602]⟩,⟨2,64298,0x110101011021,[.raw 2 0x35ddd7d 10 0x1380224020a06013302]⟩,⟨2,0x2b4d7,0x210010000111,[.raw 2 0x3df7fd5 27 0x1300201c8397d367d344b330828052702261e1d14131e1103c215]⟩,⟨2,16270,0x1101001010211,[.raw 2 0x177ddf5 12 0x13701360131020608012f02]⟩,⟨2,10973,0x1101021010011,[.raw 2 0x177ddf5 29 0xa390a3805360f3123302d2e0127021f021906180a120c0d4119012f02]⟩,⟨2,2945,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,39579,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,12185,0x1121111000,[.raw 2 0x3f5d57f 16 0x1390134012f012e012c0a0130020c04]⟩,⟨2,28182,0x1001121111000,[.raw 2 0x1f5d57f 32 0x4b39193819344b2f642e0128022702260a1d0a190a1814170a1401af1b013002]⟩,⟨2,10183,0x1110101211001,[.raw 2 0x15ddd7d 10 0x139020a020006013502]⟩,⟨2,10933,0x110120100,[.raw 2 0x3fd77df 12 0x131012f012e060136020a04]⟩,⟨2,34112,0x1000110120100,[.raw 2 0x1fd77df 14 0x131012f012e020c080138020a04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6896.length) := [(11136,0,0),(21294,0,1),(22058,0,2),(20785,0,3),(20829,0,4),(22822,0,5),(22068,0,6),(20082,0,7),(22137,0,8),(22128,0,9),(21356,0,10),(20887,0,11),(21450,0,12),(10461,1,1),(20968,1,2),(21351,1,3),(21991,1,4),(21031,1,5),(22156,1,6),(22204,1,7),(21768,1,8),(21748,1,9),(22540,1,10),(21473,1,11),(21614,1,12),(11004,2,2),(21027,2,3),(21611,2,4),(22030,2,5),(22600,2,6),(21894,2,7),(20660,2,8),(20665,2,9),(21668,2,10),(21327,2,11),(21556,2,12),(10614,3,3),(21660,3,4),(20852,3,5),(22033,3,6),(21421,3,7),(22530,3,8),(22484,3,9),(22731,3,10),(21636,3,11),(21481,3,12),(7944,3,38),(0xbe19d,3,54),(10718,4,4),(21140,4,5),(21557,4,6),(21165,4,7),(22118,4,8),(22050,4,9),(21805,4,10),(22068,4,11),(21463,4,12),(11450,5,5),(22144,5,6),(20754,5,7),(21344,5,8),(21358,5,9),(21165,5,10),(20693,5,11),(21555,5,12),(10568,6,6),(21918,6,7),(20054,6,8),(20083,6,9),(20126,6,10),(21979,6,11),(21648,6,12),(0x5f28b,6,45),(0x837f4,6,48),(0x1b8e8d,6,51),(0x15a378,6,53),(10781,7,7),(21855,7,8),(21968,7,9),(22212,7,10),(22511,7,11),(21496,7,12),(0x37c39,7,47),(10994,8,8),(21940,8,9),(21054,8,10),(21255,8,11),(21707,8,12),(11018,9,9),(21052,9,10),(21254,9,11),(21757,9,12),(10260,10,10),(22245,10,11),(21714,10,12),(10988,11,11),(21589,11,12),(0xbdbc2,11,55),(10802,12,12),(0x6d906,13,47),(0x6c3f2,13,54),(49797,13,55),(0x51a47,16,55),(0x3890b,17,36),(10986,17,57),(79897,18,35),(0x3c084,18,57),(0x1e3f0,20,47),(0x62471,21,57),(0x2455f,22,46),(99172,23,47),(0x126885,24,35),(0x207a7,24,47),(0x39013,24,54),(0x36cdd,25,55),(0x1c3d6,26,36),(0x4390d,26,47),(62976,28,47),(91742,29,29),(0x7d497,29,46),(0x91262,29,47),(0x32285,29,52),(0x7e81c,29,54),(53062,29,56),(0x5ecb0,30,55),(0x3dacc,31,36),(3096,32,36),(0x36f81,32,44),(0x32684,32,57),(0xaa6fc,33,36),(956,33,39),(0x739a8,33,47),(0x42078,33,56),(0x6a483,33,57),(0x509b5,34,46),(0x16c5df,35,53),(0x284d2,36,38),(0x1a9831,36,43),(0x315ca7,36,46),(13314,36,48),(0x8fb0b,36,50),(0x11f57b,36,53),(63707,36,56),(36610,38,56),(8353,39,55),(307,39,56),(21977,40,46),(0xaaf80,44,46),(0x44106,45,45),(0x4fddf,45,46),(0x5c143,46,54),(0x3c297,46,55),(0x6d043,47,47),(0x637e7,48,48),(0x49d52,49,57),(0xb8cb3,51,52),(0x25246,51,53),(0x251cd,52,53),(0x11fce4,52,57),(0x2b633,53,53),(0x67f02,54,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(489,![33,-13,22,-20,-14,40,19,-22,-15,-15,-17,-20,-1]),(411,![28,-6,-30,9,1,13,-36,-24,40,40,-7,-29,2]),(572,![17,18,3,30,9,4,-40,15,-23,-23,-39,6,4]),(111,![30,-37,-33,1,33,-7,12,40,-15,-15,17,-25,4])]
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
theorem conclusion : AffineWireTree.Solves t6896 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6896

namespace W113Vega13.C00.N6899
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6899
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6899.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x5dc2b923760500,0x100100121100,[.raw 2 0x37df75f 8 0x12b02012e020a04]⟩,⟨2,0x1260ed5f5d6f490,0x100100111200,[.raw 2 0x37df57f 8 0x12b020139020004]⟩,⟨2,0x175e5151ce7c0,0x1011011200011,[.raw 2 0x1d75ff5 14 0x13a0139012c022402230a012b02]⟩,⟨2,0x2174d0d69b31f20,0x200100111100,[.raw 2 0x3fdf55f 10 0x12b0201380136012c06]⟩,⟨2,0x973f5e99818e60,0x1200100111100,[.raw 2 0x1fdf55f 10 0x1380136012b06012c02]⟩,⟨2,0x1c7e009e3fdf830,0x1011011020011,[.raw 2 0x1d75ff5 8 0x12e020a04012b02]⟩,⟨2,0x41bd69f0fb44780,0x1010100120,[.raw 2 0x3f777df 10 0x1350201360224020a06]⟩,⟨2,0x2a7a1ddbce514d4,0x1001020110001,[.raw 2 0x1f7f5fd 16 0x12d0201390136012f012c012b02240c]⟩,⟨2,0x14372c9a541266c,0x1001020111001,[.raw 2 0x1f7f57d 16 0x136012f012d060139012c012b022408]⟩,⟨2,0x23d8f1b6bf7f90,0x10210101100,[.raw 2 0x3df775f 16 0x12f02013a013901360131012c02240c]⟩,⟨2,0x37b1be338cabae0,0x10120101100,[.raw 2 0x3ddf75f 28 0x12f024b364b314b307d2e022803270a1f0a190a180a12140d01af17]⟩,⟨2,0x986e5601621888,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13702012b020604]⟩,⟨2,0x6b5af895efa848,0x1011010001211,[.raw 2 0x1d77f75 12 0x1370136012f060131020604]⟩,⟨2,0x2faf986d6872d30,0x110010000112,[.raw 2 0x35f7fd7 8 0x13002013a020604]⟩,⟨2,0xf475952d04a9bc,0x1101001012011,[.raw 2 0x177ddf5 6 0x13602012f02]⟩,⟨2,0x82d79965d97724,0x1101201010011,[.raw 2 0x177ddf5 16 0x13a013901360131012c02240c012f02]⟩,⟨2,0x1bf5a3260e94df0,0x1001101111002,[.raw 2 0x1f5d57f 8 0x13a020604013002]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6899.length) := [(0x2d4e810eca31594,3,40),(0xca4f458ea160e20,6,29),(0xcad671998006ea0,6,44),(0x141aacb7ce70a510,6,53),(0x4e696260be460440,10,46),(0x4ec3e60f7a8cbf4,12,48),(0xa3665b3520a180,13,54),(0xc8e7a1a49ca6dcc,13,58),(0x67c9520df5fda80,14,36),(0x1538498ca2297a0,14,48),(0xb20381c8c29a41c,14,54),(0x16581ae051b3280,16,52),(0x37b6c9ab0ad745c,16,54),(0x3c220588bd30882,16,57),(0x667ab2ed5e3d074,16,58),(0x7047d3f6abe6900,17,36),(0x99e7b97f2bf8300,18,36),(0xb77182bba444be0,18,53),(0x4f2a6baf5fe7114,20,47),(0x27b5fde555740c0,21,53),(0x3939cf5acbf53bc,22,47),(0x57b91d4249f3ae8,22,54),(0xa7fda66519c772,22,57),(0x1a7d38018cbf2a40,24,35),(0x2647f4a2213bda0,24,48),(0x530d382b76e1020,24,56),(0xaf7fa66dd9c4f00,24,58),(0xa8576608491aa10,25,47),(0x644e66f1bdbdf10,25,53),(0x9bf74e2f8528adc,25,54),(0x47f82d31afb8b34,25,57),(0x5c2c23053bb7d04,26,54),(0x114cf0e4cfe340,29,40),(0x5cb57dc1e890350,29,44),(0xf588e218257c30,29,45),(0x3efcb1e2ff9efa0,29,46),(0x4b4d227b75bdf0,29,52),(0x8d96429f327fcf0,29,58),(0x10cb37fefc9ac0e0,31,36),(0x387d390e120ca94,31,47),(0x23a740d8ac41812,31,57),(0x1e92d18d37f340,32,32),(0x3841f89f0b3910,33,39),(0x29c13c6b326e86,35,38),(0xb72d96ae10101a,35,40),(0xe974171ded3766,35,43),(0xcd24a505c7f5b40,35,46),(0x2dac4260de3c81b4,35,49),(0x138950a1c8f02880,35,53),(0x232b0bfc1f507420,36,50),(0x1a8f2180cc0eecb0,36,52),(0x1a8d7874d87fcdcc,36,57),(0x1cdfd420cbbe95bc,36,58),(0x151d4034ea4de,39,47),(0x652a4d5ed6f9a8,39,52),(0xb697d4aae93360,39,53),(0xb73f348d87e6da,39,57),(0xe6c6324ac9144,40,47),(0x65155f9638688d,40,57),(0x5d460f32d2f126,41,47),(0xef40f2c6056d44,44,47),(0x100fab0af38dc3a9,44,57),(0x141a59cb61eabbe0,45,46),(0x5fd031cc8a170a8,46,46),(0x1ee4f7524f6e752,46,58),(0x27e419eea0f25d,47,57),(0x1995683f93aad310,48,48),(0x373445681f887b0,48,55),(0x6397e918d796710,48,56),(0x21599fdf3a483995,48,57),(0xa6eaaacdfe69e66,50,57),(0x8ef509570a20528,53,53),(0x9f14d4e1d3d4be6,53,58),(0xc4fd52351e3af1c,54,54),(0x9e4226b13e825e,55,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t6899 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6899

namespace W113Vega13.C00.N6900
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6900
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6900.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,75538,0x100100111200,[.raw 2 0x37df57f 8 0x12b020139020004]⟩,⟨2,22569,0x100100121100,[.raw 2 0x37df75f 8 0x12b02012e020a04]⟩,⟨2,14647,0x1001020110001,[.raw 2 0x1f7f5fd 39 0x12d0206d23a05ee3605ee2f642e04281527058a24502101d21f281e01aa1d01d21828100bc31b]⟩,⟨2,91850,0x1001010120001,[.raw 2 0x1f777fd 14 0x12d02013a013601340224020a0a]⟩,⟨2,75110,0x1200100111100,[.raw 2 0x1fdf55f 10 0x1380136012b06012c02]⟩,⟨2,0x32823,0x1010100120,[.raw 2 0x3f777df 10 0x1350201360224020a06]⟩,⟨2,14774,0x10120101100,[.raw 2 0x3ddf75f 28 0x12f024b364b314b307d2e022803270a1f0a190a180a12140d01af17]⟩,⟨2,0x19402,0x10110201100,[.raw 2 0x3dd7f5f 17 0x12f020a360531142302150613020d190d]⟩,⟨2,74901,0x10110102100,[.raw 2 0x3dd77df 6 0x12f02013602]⟩,⟨2,10437,0x2010110100100,[.raw 2 0x3dd77df 6 0x13802013602]⟩,⟨2,0x1d26a,0x110010000211,[.raw 2 0x35f7ff5 12 0x13002013801360134020608]⟩,⟨2,8520,0x110101021110,[.raw 2 0x35ddf57 14 0x13a013601340224020a0a012d02]⟩,⟨2,3844,0x110120100,[.raw 2 0x3fd77df 12 0x131012f012e060136020a04]⟩,⟨2,40101,0x1011011000211,[.raw 2 0x1d75ff5 8 0x139020004012b02]⟩,⟨2,9644,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13702012b020604]⟩,⟨2,4575,0x110121000110,[.raw 2 0x35ddfd7 39 0x5ee3a02933802933102932e032916270390241e2101dc1f01be1d6e180a94170136012f012d06]⟩,⟨2,49891,0x110121001110,[.raw 2 0x35ddf57 39 0x6d23a05ee3605ee2f642e04281527058a24502101d21f281e01aa1d01d21828100bc31b012d02]⟩,⟨2,43766,0x1110101021011,[.raw 2 0x15ddf75 14 0x1360224020a06013a0134012d06]⟩,⟨2,30121,0x1001101111200,[.raw 2 0x1f5d57f 12 0x13801360134020608013002]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6900.length) := [(2964,0,0),(3696,0,1),(2742,0,2),(3941,0,3),(2773,0,4),(4205,0,5),(3749,0,6),(5442,0,7),(3255,0,8),(4117,0,9),(4512,0,10),(3398,0,11),(4357,0,12),(0xb5d0a,0,53),(0x1978d,0,58),(2561,1,1),(4969,1,2),(3932,1,3),(2797,1,4),(3671,1,5),(3931,1,6),(3725,1,7),(3702,1,8),(2764,1,9),(3662,1,10),(4944,1,11),(4161,1,12),(2857,2,2),(3906,2,3),(3599,2,4),(3504,2,5),(3587,2,6),(2792,2,7),(4081,2,8),(2580,2,9),(3381,2,10),(5250,2,11),(4401,2,12),(1943,3,3),(3906,3,4),(3895,3,5),(3928,3,6),(3886,3,7),(3873,3,8),(3880,3,9),(3884,3,10),(3883,3,11),(3894,3,12),(52115,3,18),(0x23570,3,40),(0x141f69,3,43),(0x71111,3,52),(0xe4027,3,54),(0x2a5cc2,3,55),(3097,4,4),(3561,4,5),(3558,4,6),(2905,4,7),(4919,4,8),(5244,4,9),(3793,4,10),(2733,4,11),(3432,4,12),(2235,5,5),(4280,5,6),(4312,5,7),(3434,5,8),(3799,5,9),(3785,5,10),(4017,5,11),(3853,5,12),(2374,6,6),(4141,6,7),(3486,6,8),(3830,6,9),(3799,6,10),(4091,6,11),(3140,6,12),(32903,6,39),(0x50b9b,6,53),(2700,7,7),(3159,7,8),(4154,7,9),(4379,7,10),(3344,7,11),(3961,7,12),(2388,8,8),(4410,8,9),(3849,8,10),(3491,8,11),(3902,8,12),(2759,9,9),(4263,9,10),(2307,9,11),(3381,9,12),(2200,10,10),(3458,10,11),(3855,10,12),(2826,11,11),(4265,11,12),(2524,12,12),(0x10f32f,12,45),(0x1555d8,12,47),(0x209064,12,52),(0x48f9d4,12,54),(0x11072d,12,56),(0x1af08,15,47),(0x2a59e,15,54),(36984,16,52),(0x75b65,17,36),(15795,18,20),(74765,18,29),(0x5640d,18,53),(0x19f84,18,57),(0x221af,18,58),(11881,20,52),(51075,22,48),(0x7e6e6,22,58),(0x1570bb,24,35),(0x2c0f7,24,47),(0x18f23,24,54),(0x2748f,25,53),(66562,26,54),(0x223e8,29,31),(771,29,47),(73819,29,52),(0x41582,29,54),(0x1e5f4,29,57),(0x57bd8,31,35),(0xe6b95,32,36),(2007,33,39),(0x39afd,33,47),(0x4ef1e,33,54),(0x1cd91c,34,52),(0x14dda4,35,53),(0x4d027,35,57),(0x65d7d,35,58),(8503,36,38),(0x9252a,36,43),(0xb7874,36,47),(0xa4351,36,52),(0x242cfc,36,55),(0xd3fa6,36,57),(0x98f68,36,58),(54025,39,52),(36075,39,57),(11950,40,52),(0x4ad72,44,55),(0x32a5c,44,57),(0x438c6,45,45),(0x2d906,45,54),(0x40ee6,45,55),(67138,47,52),(0xbaf89,47,55),(24774,48,48),(44161,48,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(434,![31,-1,-40,0,-17,-2,14,24,16,26,13,-24,-16]),(1151,![26,8,1,0,-40,17,3,18,-22,-25,-1,24,17]),(1392,![2,1,4,0,-9,-30,13,-14,9,-8,40,33,-23]),(774,![29,-31,-40,0,13,9,-1,27,-9,31,15,-35,-4]),(42,![10,24,-9,0,-37,8,40,29,-34,-14,3,9,-34]),(17206,![4,3,1,0,-3,-2,-3,2,0,-1,2,-1,4]),(982,![40,27,11,0,-27,-25,-34,22,-1,-11,18,-7,37])]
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
theorem conclusion : AffineWireTree.Solves t6900 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6900

namespace W113Vega13.C00.N6903
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6903
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6903.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 27 → CachedRows.Data := ![⟨2,0x80a7fffd7e90253520526c,0x100100110200,[.raw 2 0x37df5ff 25 0x131027d3b643a64361934012804271e201e17640632037d15]⟩,⟨2,0x133ac162149ad5d6debf1ca,0x100100111200,[.raw 2 0x37df57f 8 0x12b020137020604]⟩,⟨2,0x35849e9f8d25fce67950d22,0x1100100111200,[.raw 2 0x17df57f 10 0x12b020c04013a020604]⟩,⟨2,0x18c67cc1237a26a99cea296,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,0x95f9f5e3d41aed3ae1d036,0x100100120100,[.raw 2 0x37df7df 10 0x13102012e020a020306]⟩,⟨2,0x2af9b04ac7c584a2f6ff8b4,0x100100121100,[.raw 2 0x37df75f 8 0x12b02012e020a04]⟩,⟨2,0x257268e38da75eb07aa9f90,0x1001010200110,[.raw 2 0x1f77fd7 33 0x1330201963b6439323603280227642446200a1f0a1e0a1d461c2819320302931b]⟩,⟨2,0x4f033a8e94eabe4a62fa324,0x10120101100,[.raw 2 0x3ddf75f 28 0x12f024b364b314b307d2e022803270a1f0a190a180a12140d01af17]⟩,⟨2,0xc556df18e6c3e5c9687e28,0x1001010201110,[.raw 2 0x1f77f57 21 0x13202053b05390538052c0420021d021902120a11]⟩,⟨2,0x24df8bbca2be4a1d319671c,0x11011000211,[.raw 2 0x3d75ff5 10 0x13a020604012b020c04]⟩,⟨2,0x4ebbffff0f2f0b5af6ea336,0x200100111100,[.raw 2 0x3fdf55f 13 0x12b02013b0136012c01250209]⟩,⟨2,0x56b8e786f866752630a67e,0x1200100110100,[.raw 2 0x1fdf5df 10 0x131020c04012c020304]⟩,⟨2,0x1bf0294cbcf08ebb8b2b3e0,0x10110102100,[.raw 2 0x3dd77df 6 0x12f02013602]⟩,⟨2,0x17c04f65f0ac50339ca0fba,0x110011000211,[.raw 2 0x35f5ff5 10 0x1300206040134020c04]⟩,⟨2,0x1f7064e3c877b9a85c3ef40,0x1101001010211,[.raw 2 0x177ddf5 27 0xf3b0a3a1e3619310a2e0221021d04150811040e0a062817012f02]⟩,⟨2,0x66d4e4c16b953696b77c8f0,0x1001010210001,[.raw 2 0x1f77dfd 31 0x12d02413b2d39143614351934042732243c2304211020121d5a0628034b1b]⟩,⟨2,0x2321c3b3502c7fdccaa1928,0x1010101120,[.raw 2 0x3f7775f 23 0x135020304053b05361e240a230220061d020d1e0c1411]⟩,⟨2,0x2123c4f4536147de752cfb2,0x110010000211,[.raw 2 0x35f7ff5 10 0x130020134020c020606]⟩,⟨2,0x2106a776471b58709bbf14c,0x110120100,[.raw 2 0x3fd77df 12 0x131012f012e060136020a04]⟩,⟨2,0x6f4802067e6eb59cbfae60,0x1010100210,[.raw 2 0x3f777f7 31 0x13502783b2d361e340531052e03281e24022116200e1f0a1d02121a11501b]⟩,⟨2,0x48fb2375716f415aedbfbf2,0x1101001011012,[.raw 2 0x177dd77 37 0x1360203db3b7d3a7d3901af3501af3102de2f032a07281e20461d1e175a1203c20603a91b]⟩,⟨2,0x1d9bda5836b388e9dd50b1a,0x1001011020011,[.raw 2 0x1f75ff5 8 0x12e02012b020a04]⟩,⟨2,0x721725cb1db97f1fc154fe,0x110101201110,[.raw 2 0x35ddf57 31 0x413b2d39143614351934042732243c2304211020121d5a0628034b1b012d02]⟩,⟨2,0x191cff68243e9f670062262,0x1010010000112,[.raw 2 0x1df7fd7 19 0x13b0205390535052e021f041c021202110f0f]⟩,⟨2,0x79300d5bbe25ed574a73c78,0x1010020000111,[.raw 2 0x1dfffd5 23 0x13b0219391934192f642e322c4b2b022803270a204b13]⟩,⟨2,0x287aaadcb7b46011ef4bcec,0x1010020001111,[.raw 2 0x1dfff55 27 0x13b0203041935193432314b2e322c192b0328022732240a204b15]⟩,⟨2,0x1f2d9a85dc4ee92c8bc2a86,0x120100110,[.raw 2 0x3fdf7d7 25 0x135022404193b193a32361930192e032802260a2032034b13]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6903.length) := [(0x100754a6b84f738530a9216,3,40),(0x2b4d800cfa78affddecda0a,6,41),(0x110e7d7e3cf92d1d63ef472e,13,54),(0x42b5919481efac7feeff4ce,13,59),(0xb85dbaaf2db77291f7f038c,15,57),(0x5a659176825478eacdd215c,16,59),(0x404203071beee644695a70,17,32),(0x6e99ef182a4ce20f33f1a8,17,39),(0x733173e1efac91ddc07c74c,18,25),(0xa782c9c8c2f51f6cdff3ee,19,54),(0x56901cf9d87ea06462af2b0,20,24),(0xa782c9c8c2f51f6cdff3ee,20,57),(0xadffd6364e14a8a6690c50,21,29),(0x150551af69d286e67fe5a8e6,21,53),(0x11f49db6bbb6405eea6c6ed8,22,36),(0xe7a76754fb5c97422fcdb48,22,46),(0x2790f3fbdca4b9075265824,23,28),(0x3f2f95fad2085c4e87f6390,23,29),(0xbc98024e6311bb00c669c48,23,35),(0x686e598672d95c21820ae8,23,40),(0x915dc764bad84949e7694,23,41),(0xa8e8ce7e2b43821cafa9d30,24,35),(0x2229ea14858442c9aa87b30,24,50),(0xab2f57acdffc01d4ab2b8d0,24,57),(0x1bc5c6c931ed488fe184478,26,36),(0xc34534a06f5b6fd5215aa82,27,59),(0xdfd002ca747731d2d775b8,28,29),(0x52be8e6ad5641074ed8410,28,40),(0x4fda0eae1f6f0fb9a8f8034,29,29),(0x1582cf83e57b753d96eaa20,29,31),(0x4eee667b3d398cb7301c7f0,29,32),(0xb5a15cc922a82a92972ebc,29,42),(0xe55ca96025b859e8e459c80,31,35),(0x4e6fdc8d47f97074449118,31,39),(0x189bfe049998bf7bf01a4d6,31,44),(0x28a2e1560c47ed9c1d58ff4,31,48),(0x37d89f553b104410137d5c0,32,32),(0x548b0b39a70042e5bf880a,32,38),(0x77ee10a9550fc380db687a,32,39),(0x2ea1345dec07da67d2b2452,32,49),(0x2b78a6508b96b530965b728,32,52),(0xe3a6410850ce677afb6812,33,39),(0x359f78cffade9d7bce5ea90,33,57),(0x1abec00d55e1528423cd32a,35,38),(0x332bd652746b139335336f6,36,38),(0x4fee241fa32625e6bd6ce70,36,42),(0x4ed332740024d17cbf281,38,39),(0xf2341cd6aec48f00177a5,39,39),(0x10ec040848d317c08d7641e,39,46),(0x1220c3620942f800050f20c,39,50),(0x17b1211c56d286c4863e14c,39,52),(0x168f8617da60c7c69bc354d,39,58),(0x16f4c35e17d48617fab313,39,59),(0x15c70bae78a48bcd6a6f18b,40,44),(0x173d3b666d4e67433a7e13,40,54),(0x1c5f58d3a45e2cf0a327c11,40,58),(0x17170ec658c57bb76e81403,40,59),(0x8c58b02382c8771981cc72,41,46),(0x2aef3cd777cbb6512748e4f,41,52),(0x1dcbed12ace2f6abfe47bc,41,54),(0x1586c24fbc7968195d322d6,41,59),(0x164b07d5f0c5f8dbee1c855,42,46),(0x13b8f5885d61b5d365be792,42,47),(0x13f1d5371b795234eede848,42,53),(0x258fb1bac2934c2a875a73e4,44,44)]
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
theorem conclusion : AffineWireTree.Solves t6903 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6903

namespace W113Vega13.C00.N6904
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6904
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6904.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,1229,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,95402,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,12027,0x100100111200,[.raw 2 0x37df57f 8 0x12b020137020604]⟩,⟨2,0x2b9ac,0x100100121100,[.raw 2 0x37df75f 8 0x12b02012e020a04]⟩,⟨2,337,0x100100120100,[.raw 2 0x37df7df 10 0x13102012e020a020306]⟩,⟨2,0x19299,0x1001010200110,[.raw 2 0x1f77fd7 10 0x133020139020a020606]⟩,⟨2,0x1b169,0x1010100120,[.raw 2 0x3f777df 10 0x1350201360224020a06]⟩,⟨2,27187,0x1110101011021,[.raw 2 0x15ddd7d 10 0x1360224020a06013502]⟩,⟨2,66985,0x10110102100,[.raw 2 0x3dd77df 6 0x12f02013602]⟩,⟨2,54882,0x2010110100100,[.raw 2 0x3dd77df 6 0x13802013602]⟩,⟨2,4685,0x1011011020011,[.raw 2 0x1d75ff5 8 0x12e020a04012b02]⟩,⟨2,75781,0x1011011000211,[.raw 2 0x1d75ff5 8 0x137020604012b02]⟩,⟨2,33091,0x110010000211,[.raw 2 0x35f7ff5 10 0x130020134020c020606]⟩,⟨2,19367,0x1101001010211,[.raw 2 0x177ddf5 12 0x13701360131020608012f02]⟩,⟨2,34365,0x110120100,[.raw 2 0x3fd77df 12 0x131012f012e060136020a04]⟩,⟨2,32947,0x1011010200110,[.raw 2 0x1d77fd7 10 0x133020a040139020604]⟩,⟨2,74056,0x210010000111,[.raw 2 0x3df7fd5 8 0x13002013b020c04]⟩,⟨2,39275,0x110020000111,[.raw 2 0x35fffd5 12 0x13002013b0138012e020308]⟩,⟨2,6324,0x1001121110000,[.raw 2 0x1f5d5ff 12 0x13b0138012e060130020304]⟩,⟨2,3064,0x1001101111200,[.raw 2 0x1f5d57f 10 0x134020c020606013002]⟩,⟨2,26378,0x1210010000111,[.raw 2 0x1df7fd5 8 0x130020c04013b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6904.length) := [(950,0,0),(1500,0,1),(1191,0,2),(1532,0,3),(1144,0,4),(2517,0,5),(1389,0,6),(878,0,7),(2356,0,8),(2405,0,9),(1061,0,10),(793,0,11),(1928,0,12),(825,1,1),(1545,1,2),(1598,1,3),(1820,1,4),(1369,1,5),(1293,1,6),(1790,1,7),(1688,1,8),(1679,1,9),(1503,1,10),(1341,1,11),(1748,1,12),(759,2,2),(1588,2,3),(1725,2,4),(801,2,5),(1426,2,6),(1817,2,7),(1799,2,8),(1695,2,9),(2198,2,10),(1952,2,11),(1451,2,12),(807,3,3),(1555,3,4),(1561,3,5),(1575,3,6),(1565,3,7),(1571,3,8),(1593,3,9),(1591,3,10),(1615,3,11),(1581,3,12),(0x6f9e4,3,15),(0x5a0db,3,24),(0xe02a9,3,48),(762,4,4),(1488,4,5),(1919,4,6),(2110,4,7),(1197,4,8),(1259,4,9),(1353,4,10),(1743,4,11),(1618,4,12),(640,5,5),(1186,5,6),(1076,5,7),(2665,5,8),(2683,5,9),(2290,5,10),(826,5,11),(1278,5,12),(639,6,6),(1551,6,7),(1810,6,8),(1853,6,9),(1928,6,10),(1754,6,11),(1819,6,12),(0xebfa2,6,53),(1397,7,7),(886,7,8),(912,7,9),(1283,7,10),(1669,7,11),(2172,7,12),(721,8,8),(1337,8,9),(921,8,10),(1113,8,11),(1236,8,12),(714,9,9),(848,9,10),(1110,9,11),(1302,9,12),(517,10,10),(2278,10,11),(1699,10,12),(1458,11,11),(1397,11,12),(755,12,12),(0x4845f5,12,50),(0x2acc8,12,52),(37333,13,54),(0x32812,13,58),(59457,14,54),(0x22d1d,15,36),(0x316b0,16,46),(0x81658,18,36),(0x29def,18,54),(86853,20,47),(0x54107,22,46),(88924,22,47),(0x5b5ca,23,35),(0xe4b81,24,35),(0x239c0,24,54),(0x2e618,27,47),(56385,29,36),(0xb36c1,29,46),(0x4e9a6,29,47),(0x77484,29,54),(90076,31,35),(0x35f38,31,54),(0x8dd2d,32,36),(29460,32,53),(0x54083,33,36),(22666,33,39),(0x411b9,33,47),(25265,33,57),(0x813b1,34,47),(97512,35,46),(0xc1752,35,52),(0x100524,35,58),(72528,36,38),(11558,36,39),(36587,36,42),(0x12dcd2,36,43),(0x133e85,36,49),(0x149c51,36,52),(0x42542a,36,55),(0x2843a,36,56),(26930,39,52),(30475,39,53),(8315,39,54),(57500,39,58),(0xca718,44,58),(77502,46,53),(0x5aca2,46,57),(0x18b28,47,48),(0x56c23,48,48),(25816,50,52),(0x2a181,51,53),(0x89697,52,53),(0x69df7,52,57),(0x205e1,53,53),(0x41698,53,55),(0x4823b,53,56),(0x3262f,54,54),(0x7ee62,55,57),(0x94503,57,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(445,![15,1,24,0,-2,35,13,-4,-40,-40,-29,5,-7]),(41,![40,-3,-16,0,-25,40,5,-36,25,25,-10,-32,-7]),(23,![40,8,-19,0,-20,-20,33,33,-13,-13,34,-10,-22]),(685,![5,-13,-6,0,31,-40,-31,10,6,6,31,3,-2]),(0x1c24e,![1,-3,-4,0,0,1,3,-1,3,3,2,-2,-1]),(399,![11,-15,-8,0,-20,-8,40,24,-28,-28,39,31,0]),(2539,![15,13,-13,0,2,-5,6,40,-4,-4,-9,-36,13])]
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
theorem conclusion : AffineWireTree.Solves t6904 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6904

namespace W113Vega13.C00.N6905
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6905
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6905.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,7431,0x100100111200,[.raw 2 0x37df57f 8 0x12b020137020604]⟩,⟨2,0x236d9,0x200100111100,[.raw 2 0x3fdf55f 10 0x12b0201380136012c06]⟩,⟨2,5196,0x1200100111100,[.raw 2 0x1fdf55f 10 0x1380136012b06012c02]⟩,⟨2,14078,0x100100120100,[.raw 2 0x37df7df 12 0x131020136012f012e020a08]⟩,⟨2,0x206eb,0x100100121100,[.raw 2 0x37df75f 8 0x12b02012e020a04]⟩,⟨2,0x281b7,0x1001010200110,[.raw 2 0x1f77fd7 10 0x133020139020a020606]⟩,⟨2,0x23d47,0x1010100120,[.raw 2 0x3f777df 10 0x1350201360224020a06]⟩,⟨2,35261,0x1011010200110,[.raw 2 0x1d77fd7 10 0x133020a040139020604]⟩,⟨2,0x23558,0x210010000111,[.raw 2 0x3df7fd5 25 0x1300201c83a7d367d344b2d0229082705261e1d321203c213]⟩,⟨2,71010,0x10110102100,[.raw 2 0x3dd77df 6 0x12f02013602]⟩,⟨2,8492,0x1001121110000,[.raw 2 0x1f5d5ff 18 0x13a01380134012e012c0a01360130012f06]⟩,⟨2,33739,0x1001121111000,[.raw 2 0x1f5d57f 32 0x2933a02933401c82f04f12e0e280b271e201e1e1e181e171e1405bc17013002]⟩,⟨2,34758,0x110120100,[.raw 2 0x3fd77df 12 0x131012f012e060136020a04]⟩,⟨2,56313,0x110010000211,[.raw 2 0x35f7ff5 12 0x13002013801360134020608]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6905.length) := [(6983,0,0),(13496,0,1),(14301,0,2),(13523,0,3),(14537,0,4),(16433,0,5),(15425,0,6),(12135,0,7),(16055,0,8),(17100,0,9),(14117,0,10),(12633,0,11),(13982,0,12),(0x20d65,0,58),(7609,1,1),(14825,1,2),(15193,1,3),(14753,1,4),(13651,1,5),(13707,1,6),(15717,1,7),(13973,1,8),(13886,1,9),(14545,1,10),(15405,1,11),(15692,1,12),(0x21088,1,46),(7727,2,2),(14716,2,3),(14360,2,4),(14192,2,5),(15602,2,6),(15548,2,7),(13573,2,8),(14012,2,9),(14522,2,10),(13830,2,11),(15341,2,12),(0xa8f7e,2,36),(7408,3,3),(14604,3,4),(14660,3,5),(13716,3,6),(15104,3,7),(0x1619b6,3,8),(15277,3,9),(13800,3,10),(14380,3,11),(14845,3,12),(0x616ad,3,48),(0xe213e,3,49),(0x2a9c3c,3,55),(7277,4,4),(14334,4,5),(13872,4,6),(14396,4,7),(14744,4,8),(14295,4,9),(14490,4,10),(15284,4,11),(14459,4,12),(6496,5,5),(16042,5,6),(14278,5,7),(15158,5,8),(14695,5,9),(17298,5,10),(14018,5,11),(14101,5,12),(7720,6,6),(12414,6,7),(14887,6,8),(13946,6,9),(13932,6,10),(14592,6,11),(14189,6,12),(0x9fd14,6,53),(0x2afac9,6,58),(6941,7,7),(14534,7,8),(15757,7,9),(14100,7,10),(15690,7,11),(15987,7,12),(7534,8,8),(12039,8,9),(13799,8,10),(15417,8,11),(13543,8,12),(0x347f71,8,47),(7414,9,9),(14864,9,10),(14364,9,11),(12910,9,12),(5732,10,10),(13900,10,11),(13457,10,12),(7165,11,11),(15157,11,12),(7734,12,12),(0x34cbd,13,54),(0x444fe,13,55),(42222,14,35),(0xa1d8f,14,36),(63771,14,53),(15647,15,47),(74123,16,47),(0x483e8,16,54),(28967,16,55),(14856,17,47),(0x77f69,20,46),(46027,20,47),(0x43885,21,47),(0x27820,22,46),(0x6b6e0,22,47),(0x2f7ea,22,52),(24412,24,29),(0x17d986,24,35),(0x1a6c40,24,36),(61389,24,47),(0x55eb6,24,54),(0x1e2e7,24,55),(3466,29,40),(0x2e0bd,29,45),(0x51f8d,29,46),(0x3b301,29,52),(0x2a235,29,54),(0x2a3d9,29,55),(2842,31,35),(0x1db2b,31,54),(0x11df69,32,36),(72889,32,53),(14379,33,39),(0x4ef7c,33,53),(0xbfeb2,36,46),(0x192c78,36,48),(0x6b4c8,36,52),(0x2131e5,36,54),(0x2a3e46,36,55),(946,39,53),(7783,39,54),(19322,39,55),(0xb37f7,43,47),(0x79e9e,44,52),(52947,45,45),(0xcb9a7,46,51),(0xc25e9,46,57),(0xf65c1,47,49),(0x267e6,47,56),(97021,48,48),(0x94661,48,55),(0x31f62,50,53),(0x5f242,52,53),(0x3b162,52,57),(0x258302,52,58),(0xb3084,53,53),(0xcb442,53,55),(0xeb60f,53,56),(0x156461,55,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(31,![40,-23,23,-14,-16,32,35,-25,-15,-15,-10,-18,-13]),(262,![38,-15,-40,-2,3,14,-36,-20,39,39,5,-30,-5]),(1899,![18,-9,-27,3,13,-18,27,40,-9,-9,19,-20,-13]),(375,![14,-23,3,12,-1,-14,-3,-18,-4,-4,40,26,12]),(837,![40,-9,12,-4,-10,30,3,5,-38,-40,-32,9,-20]),(248,![28,-27,-32,-8,6,12,10,-15,12,23,17,-15,-40]),(443,![33,3,3,12,-8,-39,1,12,-3,-18,40,17,-2]),(2404,![3,2,9,17,-6,-1,-14,16,-40,38,6,-15,-2])]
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
theorem conclusion : AffineWireTree.Solves t6905 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6905

namespace W113Vega13.C00.N6906
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6906
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6906.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x1ba3b,0x1001010200110,[.raw 2 0x1f77fd7 10 0x133020137020a020006]⟩,⟨2,59441,0x1011010200110,[.raw 2 0x1d77fd7 10 0x133020a040137020004]⟩,⟨2,0x347c9,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x28f13,0x1010100120,[.raw 2 0x3f777df 10 0x1350201360224020a06]⟩,⟨2,15934,0x1001121111000,[.raw 2 0x1f5d57f 26 0x64371934192f7d2e0128012703261e171e14320c01c815013002]⟩,⟨2,67826,0x1201101111000,[.raw 2 0x1f5d57f 29 0x6437323619343233012801270326141d0a141e1201960c01c817013002]⟩,⟨2,61109,0x10120101100,[.raw 2 0x3ddf75f 27 0x12f020a370f360f3123302d2e0127021f021906180a120c0d4117]⟩,⟨2,6500,0x10110201100,[.raw 2 0x3dd7f5f 17 0x12f020a360531142302150613020d190d]⟩,⟨2,69351,0x100100121100,[.raw 2 0x37df75f 8 0x12b02012e020a04]⟩,⟨2,15559,0x1000120111100,[.raw 2 0x1fdf55f 12 0x12f012e012b020c08012c02]⟩,⟨2,27384,0x1110101011021,[.raw 2 0x15ddd7d 10 0x1360224020a06013502]⟩,⟨2,37676,0x110020000111,[.raw 2 0x35fffd5 26 0x1300264371934192f7d2e0128012703261e171e14320c01c815]⟩,⟨2,0x1c5e9,0x210010000111,[.raw 2 0x3df7fd5 29 0x130026437323619343233012801270326141d0a141e1201960c01c817]⟩,⟨2,18105,0x110120100,[.raw 2 0x3fd77df 12 0x131012f012e060136020a04]⟩,⟨2,9016,0x1101001210011,[.raw 2 0x177ddf5 17 0xa360531142302150613020d190d012f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6906.length) := [(6895,0,0),(12611,0,1),(12370,0,2),(13237,0,3),(12980,0,4),(13505,0,5),(11939,0,6),(12988,0,7),(11447,0,8),(11394,0,9),(11189,0,10),(12778,0,11),(11910,0,12),(0x58fb5,0,55),(6270,1,1),(12451,1,2),(11606,1,3),(12053,1,4),(11548,1,5),(13244,1,6),(12833,1,7),(13006,1,8),(13757,1,9),(14332,1,10),(12097,1,11),(12083,1,12),(6668,2,2),(11839,2,3),(11839,2,4),(12437,2,5),(14074,2,6),(12492,2,7),(12595,2,8),(12653,2,9),(13078,2,10),(12249,2,11),(12634,2,12),(6120,3,3),(12452,3,4),(12054,3,5),(12931,3,6),(11451,3,7),(13482,3,8),(13326,3,9),(14505,3,10),(13174,3,11),(11537,3,12),(0x1dd7ab,3,48),(6608,4,4),(13200,4,5),(11424,4,6),(12055,4,7),(12995,4,8),(13309,4,9),(12356,4,10),(12187,4,11),(12557,4,12),(7505,5,5),(11637,5,6),(11595,5,7),(12490,5,8),(12542,5,9),(10585,5,10),(11528,5,11),(12871,5,12),(7621,6,6),(12912,6,7),(11911,6,8),(10922,6,9),(13022,6,10),(13659,6,11),(12566,6,12),(6855,7,7),(12349,7,8),(13689,7,9),(13922,7,10),(11595,7,11),(11870,7,12),(6507,8,8),(12362,8,9),(11983,8,10),(13192,8,11),(13611,8,12),(6293,9,9),(11054,9,10),(12161,9,11),(13949,9,12),(6418,10,10),(14523,10,11),(12972,10,12),(81199,10,24),(0xba691,10,53),(0x42fee,10,54),(7190,11,11),(11613,11,12),(6671,12,12),(0x53b410,12,36),(0x3b807,12,46),(0x3de8bf,12,47),(0x136a24,12,48),(0x249722,12,52),(0x3d9c8,12,53),(0x8f25b8,12,54),(0xe699a,12,55),(0x387a6,14,36),(13664,14,47),(0x5f16a,14,55),(0x1dffd,16,46),(0x37ffa,17,47),(0x26957,18,55),(0x74985,19,47),(0x662b4,20,47),(66180,20,52),(58798,20,54),(66241,21,55),(0x323e9,22,24),(34455,22,47),(0x5181a,22,52),(23307,22,53),(0x12ba9c,24,35),(43451,29,36),(0x209b3,29,45),(0x4cf6f,29,46),(0x33b8e,29,47),(0xc2580,29,54),(0x61fbe,33,36),(5753,33,39),(59455,33,44),(0x56406,33,47),(14884,33,50),(0x2167d,33,51),(0x1de79,33,53),(0xb7323,34,46),(0x59760,35,53),(0x25c24d,36,36),(0x1c908,36,38),(0x22a12d,36,46),(0x2ab055,36,48),(0x5295b3,36,52),(64036,39,46),(26625,39,48),(0x1104f5,44,52),(0x830cc,45,46),(0x78b6f,45,52),(0x225bf,45,55),(0x33899,46,49),(0x1f6a1,46,51),(0x13fbfe,46,54),(53850,46,55),(0x1d464,47,51),(0x53abb,47,54),(0x5a94f,48,48),(38571,48,50),(0x5576a,48,54),(0x32d8e,50,52),(80592,51,53),(0xa9a33,52,54),(0x39c16b,52,55),(0x4b8e6,54,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(20,![14,-12,24,-13,-14,23,40,-9,-15,-23,-16,-8,-5]),(191,![15,-29,-10,-37,-7,3,12,-23,22,40,38,-22,-14]),(348,![29,-18,-19,1,22,40,-40,-13,-3,1,-34,-14,-7]),(97977,![4,-3,-4,2,3,-2,3,3,1,-4,2,-1,-1]),(2214,![11,17,2,-19,-5,-7,-6,40,-22,12,-4,-32,-7]),(1337,![9,3,17,-12,-19,36,11,-4,-21,-29,-40,2,0]),(345,![35,-40,-24,-9,7,25,-11,-2,-17,17,10,-3,-22]),(1471,![22,8,-5,27,-5,-24,13,11,-19,-36,17,40,-34])]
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
theorem conclusion : AffineWireTree.Solves t6906 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6906

namespace W113Vega13.C00.N6912
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6912
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6912.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x40148,0x1010010201110,[.raw 2 0x1df7f57 25 0x13702053b053905360f31052c021f041d021c041908121915]⟩,⟨2,37898,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,96622,0x10120101100,[.raw 2 0x3ddf75f 8 0x12f02012e020b04]⟩,⟨2,0x22b32,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13802012b020604]⟩,⟨2,0x1d6da,0x1011011000211,[.raw 2 0x1d75ff5 8 0x138020604012b02]⟩,⟨2,32505,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,45488,0x1001101111200,[.raw 2 0x1f5d57f 21 0xf3b0f340a2402210220041d0219280c1411013002]⟩,⟨2,49251,0x110121001110,[.raw 2 0x35ddf57 8 0x13a020604012d02]⟩,⟨2,0x34069,0x110010000211,[.raw 2 0x35f7ff5 21 0x130020f3b0f340a2402210220041d0219280c1411]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6912.length) := [(381,0,0),(1962,0,1),(1603,0,2),(1622,0,3),(3002,0,4),(2987,0,5),(1507,0,6),(1654,0,7),(2000,0,8),(1982,0,9),(645,0,10),(1884,0,11),(2005,0,12),(832,1,1),(1981,1,2),(1996,1,3),(2142,1,4),(2095,1,5),(1819,1,6),(2122,1,7),(1916,1,8),(2020,1,9),(1807,1,10),(1594,1,11),(1847,1,12),(953,2,2),(1847,2,3),(2345,2,4),(2170,2,5),(1694,2,6),(1881,2,7),(1876,2,8),(1940,2,9),(1788,2,10),(1795,2,11),(1916,2,12),(911,3,3),(2368,3,4),(2169,3,5),(1671,3,6),(1818,3,7),(1921,3,8),(1911,3,9),(1777,3,10),(1890,3,11),(0xe1fd7b,3,12),(0xa7f92,3,29),(20719,3,39),(0x23b28,3,40),(0x764d0,3,44),(71716,3,46),(0x89b1f,3,47),(0x416fc5,3,54),(0x18e86c,3,55),(0xb239f,3,56),(205,4,4),(757,4,5),(3287,4,6),(2148,4,7),(2054,4,8),(1948,4,9),(3147,4,10),(2256,4,11),(1855,4,12),(0xf342c,4,55),(585,5,5),(2400,5,6),(2141,5,7),(1927,5,8),(1889,5,9),(2688,5,10),(2411,5,11),(2014,5,12),(416,6,6),(1773,6,7),(1833,6,8),(1851,6,9),(1798,6,10),(1499,6,11),(1784,6,12),(971,7,7),(1869,7,8),(1951,7,9),(1751,7,10),(1938,7,11),(1799,7,12),(977,8,8),(1923,8,9),(2029,8,10),(1992,8,11),(2049,8,12),(980,9,9),(2023,9,10),(1958,9,11),(2015,9,12),(661,10,10),(1303,10,11),(1796,10,12),(0x34c0ef,10,46),(969,11,11),(2223,11,12),(1324,12,12),(0x64772,12,33),(0x9121c7,12,36),(0xe820d,12,43),(0x17f57d,12,46),(0x247458,12,48),(0x3a556f,12,50),(0x56d602,12,53),(0x89c31,12,58),(0xabdda,13,36),(0xaf86b,18,46),(0x1db05,18,58),(52381,18,59),(0x50844,22,46),(46932,25,48),(0x2fee9,25,55),(0x296de,25,57),(0x4333c,25,58),(68545,26,46),(0x1a3c3,26,55),(0x10e0ad,29,36),(0x195da,29,46),(0xb1687,29,48),(0x1caa0,29,57),(0x6fb08,29,59),(31817,32,46),(0x37da2,32,55),(1036,33,39),(0x1f86d,33,46),(2823,33,54),(0x68bb8,33,55),(0x9f3be,33,58),(0x1684c7,35,36),(0x1d3d0a,36,44),(29273,36,45),(20690,36,51),(0x43b48e,36,54),(0x139c33,36,56),(0x7bdd2,36,59),(10588,39,56),(11920,39,57),(20894,39,59),(3802,40,55),(66469,40,57),(260,40,59),(0x169060,44,57),(0x513df,44,59),(82763,45,46),(0x6b6dc,45,55),(0x4e78e,45,59),(0xc57c5,46,46),(0x5976b,46,52),(0xcabe6,46,56),(0x99391,47,55),(0x1b24cb,48,55),(361,50,59),(0x61313,51,53),(28806,51,58),(0x8b2bf,52,54),(0x14af03,52,58),(0x24a2a,53,54),(0xec505,53,56),(62659,53,59),(0x9d0f6,55,57),(0xe45c4,55,58),(0xc6cad,57,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1519,![40,-14,-4,0,-21,8,-28,11,-3,-3,-27,20,11]),(444,![29,-4,10,11,-40,-20,25,11,2,2,15,5,0]),(1395,![22,-25,-3,0,15,13,-40,11,-2,-2,-16,-12,1]),(2952,![40,8,0,0,-15,-26,-13,1,-6,-6,32,16,1]),(3578,![3,5,2,0,-3,-1,4,14,-7,-3,0,-13,-40])]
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
theorem conclusion : AffineWireTree.Solves t6912 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6912

namespace W113Vega13.C00.N6913
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6913
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6913.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x260de22968f86ba29232,0x11010000211,[.raw 2 0x3d77ff5 10 0x13902012b020c020606]⟩,⟨2,0x5708fdd6dde6c417d5f0,0x11011000211,[.raw 2 0x3d75ff5 10 0x139020604012b020c04]⟩,⟨2,0x4b4504cf75ba407b295e,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x4b2d485dbfc1f1014dc,0x100100110200,[.raw 2 0x37df5ff 10 0x1310201380206020306]⟩,⟨2,0x2caaab805165e91b8962,0x100100120100,[.raw 2 0x37df7df 10 0x13102012e020a020306]⟩,⟨2,0x354801ce26558659f912,0x1001010100120,[.raw 2 0x1f777df 10 0x13302013b0206020306]⟩,⟨2,0x6a28765632d15d1c427c,0x1001010101120,[.raw 2 0x1f7775f 8 0x13202013b020604]⟩,⟨2,0x75b79ae3bdb22c1250,0x1002100111100,[.raw 2 0x1fdf55f 8 0x134020c04012c02]⟩,⟨2,0xa0fab73cb83a85f1cea,0x10120100100,[.raw 2 0x3ddf7df 10 0x13602012e020b020306]⟩,⟨2,0x381600f2a9a1807f835e,0x10120101100,[.raw 2 0x3ddf75f 8 0x12f02012e020b04]⟩,⟨2,0xea67e10b4b666b85302,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,0x3cf8407d6b17977513c4,0x1001020110001,[.raw 2 0x1f7f5fd 8 0x12d02013a020604]⟩,⟨2,0x237c21beed83f14bdad8,0x110121001110,[.raw 2 0x35ddf57 8 0x13a020604012d02]⟩,⟨2,0x1c79117788b297bf6fee,0x110101011021,[.raw 2 0x35ddd7d 10 0x13b0206020306013302]⟩,⟨2,0x26b7881f89b616b6fe64,0x1010010201110,[.raw 2 0x1df7f57 29 0x137020f390a36053519310f2c0420021f061d0619021714120a063219]⟩,⟨2,0x3aaad6a1c5f8850706c4,0x110010000211,[.raw 2 0x35f7ff5 10 0x130020134020c020606]⟩,⟨2,0x3077df756ecaa59edba4,0x1110010000211,[.raw 2 0x15f7ff5 10 0x130020c040134020604]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6913.length) := [(0xe1107a2a9022820bd5ee,2,55),(0x180d2461e3d714286fc0,3,22),(0x15d823d7fb1c37466f30,3,31),(0xacfbacbfdef13fcece6,3,38),(0xa106c15181677a40e688,3,40),(0x21bfee7213d8c6674932,3,42),(0x791c058eb2c024b974a2,6,39),(0x80effae96f59190651d0,12,26),(0x51f80b90d0635d8c3f8,12,41),(0x228abcf43530c978ce26,14,44),(0xe7931135ec1fb2eff2e2,14,55),(0xa6050a9aa31acb218908,17,53),(0xc341da9a0cf9ade99fc,17,55),(0x2ef778a01a3274f370c8,18,24),(0xb26a3a0d10c5b94a8a6,18,39),(0x2b093d3d43188e07c4e,18,40),(0xfba9fa0f9f7c6282b814,18,48),(0x71d3f387fdf8ae5f1598,18,53),(0x1016ee4f7066f61da0c2c,18,54),(0x15161959832423877be4,18,58),(0x255acb2f421485eddc98,21,46),(0x12f50a9c74053f7cd758a,22,46),(0x96e63e22b3841ccaab70,22,47),(0xb408beea5ebee8f3a766,22,48),(0x24eead6ad22e978d2fde,22,57),(0x367329c60002ec38486,23,53),(0x4d0cd7340696bc053fc,23,57),(0x15237cfca1b544b9617cc,24,55),(0xbf50224886e9fd137462,24,59),(0x10672378823c2d23df094,25,46),(0xb4b30f2ccd719409b33a,25,54),(0x3f438162ebc65a296b7a,26,55),(0x82864905e7e124ef5dae,28,46),(0x23b88ec15e5c6c6a08c,29,38),(0x4e53b91f9fcf6b92192,29,39),(0x1cf8096839c4fb5f76c,29,40),(0xe75045e24d8710626d36,29,46),(0x292dec5468196a0851aa,29,58),(0x3b6f0b806e7a764924f2,31,48),(0x304a961bdfc4201c8a86,31,59),(0x4db2ee054a16a336d33a,32,46),(0x2a51d2aa46a5db47664ec,33,36),(0x3a347396e27d071909da,33,48),(0x1fa32066210073c26f04,33,55),(0x3c6c59a13386851c5a2e,36,38),(0x177e95b4edbe90f596ec,36,39),(0xa3dbd276870b278954360,36,56),(0xf5da7e5edae37baae79e,36,57),(0x49571c7e653b479aee58,36,58),(0x3afa9380c94729b04ac2,36,59),(0x9e0e8e96f95f07f75ad,38,59),(0x400b6337e1e6c90820,39,39),(0x9633700c44252c55eed,39,52),(0xdf81445dbbee7d7e6fa,39,54),(0x1b8d1ff9d3ce09cbff17,40,46),(0x1b93318c4ce3d39bba2f,40,52),(0x3041b9233850f9dad5033,43,55),(0x3d3ef7924f6058cf8f9e8,44,56),(0x3f955210ee18596459767,44,57),(0xe7b55d355f16383685d9,45,45),(0xe4745885058d18beb9f,45,46),(0x6fb75ee5909af726f140,45,50),(0x3647334f869d5be4eb8c,45,52),(0x5cb187c4e6ee3f3dff71,46,52),(0x1667b2439448adc08e053,47,47),(0x89b15f0b44cc0eac2127,47,53),(0xbaeb96825c33ea171d46,49,49),(0x22acc83088694929926c7,50,50),(0x88e605b85edb9369ce77,50,52),(0x144e964b7f0b5360a1ac7,52,53),(0x9e5d698e3fa2f07bf08b,53,54),(0x183c065750d8ede4ed4ba,54,54),(0x20f6dd13ce404ca1fe4e3,55,55),(0x3d0bd508aff065dcb6ea,56,59),(0x978447b0faf64ca55404,58,59)]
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
theorem conclusion : AffineWireTree.Solves t6913 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6913

namespace W113Vega13.C00.N6914
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6914
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6914.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 29 → CachedRows.Data := ![⟨2,0x2d9fe6e4cd1efba64d4c8,0x1011011200011,[.raw 2 0x1d75ff5 42 0x89a3a01af38079d3701af3603db2c092a17281c2704d82401a01f02ac1d02ac1901d2160e881b012b02]⟩,⟨2,0x34c58d0b5b95fc8906ea,0x1011011000211,[.raw 2 0x1d75ff5 8 0x138020604012b02]⟩,⟨2,0x17ea3818007be41f0d17a,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x138b8215b2877bc93344,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,0x3ecdfef98e112a992ad6,0x1110010000211,[.raw 2 0x15f7ff5 10 0x130020c040134020604]⟩,⟨2,0x42ba85de3f2402894182a,0x1110010000112,[.raw 2 0x15f7fd7 16 0x130020c04013a0134012c022402030a]⟩,⟨2,0x4982b5e1cd3763015589e,0x110010000112,[.raw 2 0x35f7fd7 29 0x130025f3a193819340127642408210a1d121708141212019603018c17]⟩,⟨2,0x1987eddd242f66efceaf2,0x110010001112,[.raw 2 0x35f7f57 35 0x13002030406873a7d387d34082a022707842401821d321850171e1432121e1107cf19]⟩,⟨2,0x2a9242ecf5b6b1e92c022,0x110010000211,[.raw 2 0x35f7ff5 10 0x130020134020c020606]⟩,⟨2,0x366a9d6c2bc27be099f8,0x100100120100,[.raw 2 0x37df7df 10 0x13102012e020a020306]⟩,⟨2,0xf07c2813a0d3c7bac95a,0x1100100110200,[.raw 2 0x17df5ff 12 0x131020c0401390206020306]⟩,⟨2,0x3d602db80f6fb920ab67c,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x5f485751450a0402411e,0x11011000211,[.raw 2 0x3d75ff5 10 0x139020604012b020c04]⟩,⟨2,0x4d5842597f2c41801b860,0x1001010200110,[.raw 2 0x1f77fd7 25 0x13302053a053001283c24322308210220021d0a1c14033715]⟩,⟨2,0x2f1954e3b273bca940af8,0x1001010201110,[.raw 2 0x1f77f57 31 0x1320201fa3a193601fa300829022804a624642364201e1d501c0a12048d17]⟩,⟨2,0x2dd7986ff4483ab3e1f40,0x1002100111100,[.raw 2 0x1fdf55f 8 0x134020c04012c02]⟩,⟨2,0x264b34c2246567204277e,0x2100111100,[.raw 2 0x3fdf55f 8 0x13402012c020c04]⟩,⟨2,0x2eab1110763a66ca6e320,0x1010200110,[.raw 2 0x3f77fd7 27 0x13502143a0a37053001280a2408210220021d041206100a0c1e17]⟩,⟨2,0x14a244c79d65a1def346c,0x10110200100,[.raw 2 0x3dd7fdf 12 0x13602013a020b0203020108]⟩,⟨2,0xf139472e173b7c7f73fc,0x10110201100,[.raw 2 0x3dd7f5f 10 0x12f02013a020b020106]⟩,⟨2,0x148d468ea1eec22982d28,0x101021011011,[.raw 2 0x377dd75 14 0x12e012c012b0203080136020c04]⟩,⟨2,0xc4c4aeccc8dbb089c894,0x1101021011011,[.raw 2 0x177dd75 10 0x12e020b020306013602]⟩,⟨2,0xd3fa8d917c2c8c6e505a,0x1001010211001,[.raw 2 0x1f77d7d 33 0x12d020304413a143714350f312830052f0a2b04275a2414230e210620121d4b1b]⟩,⟨2,0x571e266ced3908704458c,0x10120100100,[.raw 2 0x3ddf7df 10 0x13602012e020b020306]⟩,⟨2,0xc37633fbea31529869bc,0x1101111002,[.raw 2 0x3f5d57f 16 0x13a0134012c022402030a0130020c04]⟩,⟨2,0x1f201ea3555eb05746fb6,0x1001011020011,[.raw 2 0x1f75ff5 8 0x12e02012b020a04]⟩,⟨2,0x1aa03044a476ca40c0bd4,0x101101210001,[.raw 2 0x375ddfd 25 0x193a19352d3101280a1f0a1d081c081b081912125a15013702]⟩,⟨2,0x135bf3abb7c434793f7e0,0x110200110,[.raw 2 0x3fd7fd7 33 0x135022404323a0f380f371930192b0128012706200a1d0212060d140c6403281b]⟩,⟨2,0xc99140b1bf8c19aed6c2,0x1010010201110,[.raw 2 0x1df7f57 25 0x13702193a19352d3101280a1f0a1d081c081b081912125a15]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6914.length) := [(0x3e775ce3c31c29bccc89c,3,38),(0x898550ff82aed679ade40,3,40),(0x2ed8f2c69e9820acf1d6e,3,41),(0xda412cb532e1e3439a2c,13,13),(0x1cdb396c57053261ed91c,13,46),(0x2a088000fc81f823b55c,14,39),(0xc5cca6175cde169a48a58,14,48),(0xea4b1779b7c2cd2b3f194,14,55),(0x350fd4dcaac8801ff24aa,18,43),(0x167e9dd3d5ac61f204d512,18,49),(0x6c68822a0bf3de3ea81e0,19,58),(0x2655f6e1e0ec1a6971a1b0,20,36),(0x72df8c45d55fffa5be6aa,20,53),(0x9fe6b8aa1b0d48848c184,21,48),(0xb51c0d5fedf7f1812d194,22,36),(0x10f7b6b124da5c1ea2a9f6,22,46),(0x49c14a56abb9a9352a13a,22,48),(0xde4072715d3c002e0576,22,53),(0x334c767cfdcf67ea3199c,24,29),(0x21a02489748f9c5da911a0,24,36),(0x256764880d6d786f082a38,24,55),(0x205f17fb52e271fded5f8,24,58),(0x12dfed2ed614c17e063720,25,46),(0x13ab24427b815c1de4afc,25,52),(0x343c5d6bf316f952f1e02,25,58),(0x84e656f03db484fd8b23c,28,36),(0x46f94342313bcdc176f4,29,29),(0x16a14cb06370dd1a3ab6,29,38),(0x127c3e99cb1b3f024a710,29,39),(0xab559f5e41825c9997c6,29,40),(0x41ecdbd08fbf7015c78f8,29,44),(0x1666362cb4ea4aeddfa85c,29,46),(0x1951911564c6f23257cae,29,53),(0xd1d119df7d85bce3f8152,29,54),(0x4931bf816fefe9ea1747c,31,33),(0xa633c685e797671e91b88,31,55),(0x11b70cf2f554cb4eb521b6,31,58),(0x1c341d5e66c3e8a78de74,32,32),(0xcd76a5a7b27002cb9cc,32,39),(0x6ef17bb3b7c7a3f0d178,33,39),(0x87be75f4770b2af46da72,33,48),(0x478a227513fe1d9c36986,33,55),(0x1d6c9e2634fe9c8649b70,36,38),(0x365728373be96f530a1ca,36,42),(0xd0b2292ad1f8b7af79a,39,39),(0xf3c6c7f38a5492fcb871,39,46),(0x14b997ce8c1355387b8ac,39,53),(0x6f0d128c308d9931c235,39,57),(0x2bc66ddfa18c5605bb7ab,39,58),(0xef26d83f8f0e29c35b5,40,40),(0xc3fbbfdc7651a4fae632,40,47),(0x191c07296cb1d32340e37,40,57),(0x462ffcca779bd9814e547,40,58),(0xeaa02addd1c99e141798,41,46),(0xfb46b1d064894603439d,41,52),(0x1c8d5d430f367399596c7,41,57),(0x9bd550677f7dddfc2327,41,58),(0x1ab9c7f5366a45502265ab,47,47),(0xb2f4e210594b582dfe569,47,54),(0xc826755e5229d4569f71d,49,49),(0x2c5f7a0134d3af23bb9171,50,50),(0xe82ae12575404795ab4fd,53,58),(0x4e733defe0288bca5fa52,54,54)]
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
theorem conclusion : AffineWireTree.Solves t6914 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6914

namespace W113Vega13.C00.N6915
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6915
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6915.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x9414171b53367297c40,0x210010000111,[.raw 2 0x3df7fd5 8 0x130020139020904]⟩,⟨2,0x4b6d1ebee4bae73dff4,0x1012010000111,[.raw 2 0x1df7fd5 10 0x1380201390134012c06]⟩,⟨2,0x12a1d6e00abd62df710,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13802012b020604]⟩,⟨2,0x4188f9c3008ddad289a,0x110020001111,[.raw 2 0x35fff55 31 0x1300203044b397d361934193301962e03280227141d0a190a18141101af17]⟩,⟨2,0x8592c2ffffcc1d97170,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x369642ae72fac0edb4,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x3de0db878d706979da,0x1201101111000,[.raw 2 0x1f5d57f 8 0x139020904013002]⟩,⟨2,0x4a09981a0f0d8dd5488,0x100100120100,[.raw 2 0x37df7df 10 0x13102012e020a020306]⟩,⟨2,0x298a119ba9d695c092c,0x1011011000211,[.raw 2 0x1d75ff5 8 0x138020604012b02]⟩,⟨2,0xfca042558a995b0c42,0x1001100111200,[.raw 2 0x1f5f57f 10 0x134020c040130020604]⟩,⟨2,0x21a6d372645d354930a,0x1001121110000,[.raw 2 0x1f5d5ff 31 0x4b397d361934193301962e03280227141d0a190a18141101af170130020304]⟩,⟨2,0x154581713f14df68fe6,0x1002100111100,[.raw 2 0x1fdf55f 8 0x134020c04012c02]⟩,⟨2,0xcd16ee0822d6bde3f28,0x1010200110,[.raw 2 0x3f77fd7 10 0x135020139020a020006]⟩,⟨2,0x9f122051286b966ea80,0x10120101100,[.raw 2 0x3ddf75f 8 0x12f02012e020b04]⟩,⟨2,0x28867600972229aa138,0x1010010201110,[.raw 2 0x1df7f57 23 0x13702053605340a310a2c021d021906120a060a001413]⟩,⟨2,0x19865c2f264ba98870,0x1110101211001,[.raw 2 0x15ddd7d 10 0x139020a020006013502]⟩,⟨2,0x19e2aaf3f473d2a8e4,0x1101001211011,[.raw 2 0x177dd75 25 0x5390a320530052e14230221041d04120a0c0a030f15013602]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6915.length) := [(0xd7baa52df5f751363e,0,40),(0xeaecbc6389a3ff2dad0,3,26),(0xcfe154e83d9e2a079f4,3,40),(0x52db80e46e8e0749b06,3,41),(0x781fdbeaa135784de6,6,39),(0x15b77bbee2c888fd0814,13,46),(0x167efdda5dcaefe49dfc,13,48),(0x32833274d674caf30ee,14,55),(0x52e8163b77ed73c3a90,14,57),(0x60be56b0366fe442a8a,15,48),(0x126833cd526f08302e66,16,52),(0x6799d366f7c23efe3a6,16,56),(0x8d59ae8dc87f920c08c,17,57),(0xd7d8467a16c245123b0,18,45),(0x7a6667a6d5a1d6306,19,52),(0x322c3b70e9f0da1c0a6,19,53),(0x14840106c2773d78d0e,21,46),(0xfb666dc7eb99e752e4,21,47),(0x8e661f92069090e683e,21,57),(0x146f3bae76a115257b06,22,46),(0x1eba8023136d7bba6c6,22,47),(0x1874646c8fbb0af56fa6,23,54),(0x1239febaa5d14f73270,24,29),(0x5062da9f95b7c4fd5e8,24,33),(0x2995d59bf20340b5ebd4,24,55),(0x13ac6adff516b615c27e,25,46),(0xce7cfa99623c3ab86d8,25,47),(0xaf429025c705b217f26,25,52),(0x191e46e6ac8baffc7a,25,53),(0x359eba8bf5bf9e467e68,26,36),(0x9d5dc36f1d8c501d24,28,36),(0x52da2900c383c7550b8,29,29),(0x3041a49a3bbc3c4f828,29,44),(0x6c8bea8abf2802c5b14,29,45),(0x25fefdeba649f778474a,29,46),(0x1db0835070e3acdb5b12,29,47),(0xdbbd69f691215b07000,29,48),(0x161176569da8f6c87bda,29,52),(0xbc9b9435ad4cc81dee,29,56),(0x2b2f17c629d41afd6ba,30,46),(0x4160326aaea2d449f84,31,55),(0x19e42cd03d192e4a9398,32,36),(0x949759d473403f3a7f8,32,46),(0x538d61cb1b1e96fb67a,32,57),(0x14ada545b1b0320277e,33,39),(0x1bb9ca1f29d74edc042,33,46),(0x13710d93292650e62d36,33,47),(0x20dae008521348bce26,33,48),(0x7f6a0f63a0caa9d63e6,33,53),(0x4024e565b1804cdabd2,33,54),(0x12f37ab418011a2e6bee,33,55),(0x1eacb1bea02c76f6fb48,34,52),(0x1b47cb4711cab5acd2,36,40),(0x40f162ea1b75cf1c118,36,42),(0x11aff5f333282e4ecf58,36,49),(0xd724cacc0fc468b228,38,55),(0x25abf7d2106af1f6f6b,39,56),(0xccc322f33504529bc8,40,45),(0x15e5764ba899da126e,40,48),(0x19ee5f75be40749a398,40,56),(0x1ef76c8960062d42a0,41,52),(0x1044024ef019a9103d7d,45,45),(0x751c79394e521050303,45,52),(0x17ba6bf9469abe7f751b,46,55),(0xc152914219b6dcd1729,47,54),(0x2a6fcd2ed7ea65186af1,48,48),(0x472d67ed72d90799123c,48,55),(0x13642325ffaa55bafd5f,49,57),(0x4e8db319b9ec58c7fa18,50,53),(0x11b4a8e096285e6b0514,51,53),(0x26fc612019e0a3f8b9a1,52,57),(0x4db7eb149ecc30cdf46,53,53),(0xb7eb22f024fa90acc72,53,55),(0x2fbff41635cee268be70,54,54),(0x588eacee5fc42c86de4,55,56)]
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
theorem conclusion : AffineWireTree.Solves t6915 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6915

namespace W113Vega13.C00.N6916
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6916
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6916.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0xb424847851eb6,0x210010000111,[.raw 2 0x3df7fd5 10 0x130020138020c020906]⟩,⟨2,0xe512f9a117ae6,0x1210010000111,[.raw 2 0x1df7fd5 10 0x130020c040138020904]⟩,⟨2,0x57ff3cf66c2c,0x110020001111,[.raw 2 0x35fff55 34 0x1300203044b387d36193401962e192d03270226141d0a190a18141201960c01af19]⟩,⟨2,0x1735bb742a7d22,0x1010200110,[.raw 2 0x3f77fd7 12 0x135020138020c020a020008]⟩,⟨2,0x76246e2a95d16,0x1001010200110,[.raw 2 0x1f77fd7 10 0x133020138020a020006]⟩,⟨2,0x1961d2dad476a0,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x65e49d5203fb8,0x1201101111000,[.raw 2 0x1f5d57f 10 0x138020c020906013002]⟩,⟨2,0x2079314abb674,0x1001100111200,[.raw 2 0x1f5f57f 10 0x134020c040130020604]⟩,⟨2,0x425983d66cf20,0x1001121111000,[.raw 2 0x1f5d57f 26 0x64381934192f7d2e0128012703261e171e14320c01c815013002]⟩,⟨2,0x23ed6ad42b78c,0x1002100111100,[.raw 2 0x1fdf55f 8 0x134020c04012c02]⟩,⟨2,0x39dce51f445be,0x11010200111,[.raw 2 0x3d77fd5 23 0x53605350530021d021c021a021602150f110138020c04]⟩,⟨2,0x249bd56afbfea,0x1011010200111,[.raw 2 0x1d77fd5 28 0x37313730372d012a201d0a1a3616361516140a0f6e0c028e17013802]⟩,⟨2,0xf309a00ccb5f8,0x10120101100,[.raw 2 0x3ddf75f 8 0x12f02012e020b04]⟩,⟨2,0x41c4700c4dbc,0x120111100,[.raw 2 0x3fdf55f 12 0x12f012e012b06012c020c04]⟩,⟨2,0x2188e6c420d64,0x1000120111100,[.raw 2 0x1fdf55f 12 0x12f012e012b020c08012c02]⟩,⟨2,0x7ad87f56ea14,0x110101211001,[.raw 2 0x35ddd7d 10 0x138020a020006013302]⟩,⟨2,0x4e94ea5dfa84,0x1110101211001,[.raw 2 0x15ddd7d 12 0x138020c020a020008013502]⟩,⟨2,0x1bd6131d66db0,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x1019a240a418,0x1211011001011,[.raw 2 0x1d75f75 10 0x12c020c020306013102]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6916.length) := [(0x78c3755eafd7b8,0,56),(0x45fe0a94fd8d00,2,56),(0x700d31ced30c48,3,13),(0x9c9032fe1e56a0,3,22),(0x15b846a2d7c088,3,26),(0x315ec7f0da87a0,3,29),(0x3a7936b52cc14,3,41),(0xdaafbc56e76a10,3,45),(0x80e6ac9dbdcc0,10,29),(0x31092b621c738,10,40),(0x4b3d686ce89470,12,32),(0x70612d65b36f3c,12,33),(0x245db34cfe2ba4,13,46),(0x3778c23aac0ec,14,29),(0x1d8da6300406b0,14,46),(0x207dfb67018eb0,14,55),(0x83d6d95d10b80,16,48),(0x963f5350804c0,18,45),(0x3946ae76d73558,18,52),(0x5bca3335df6f4,18,54),(0xc52032f425c1c,18,55),(0x37774970979880,21,36),(0x13346e8e1204a0,22,24),(0x72518a54f1df4,22,29),(0x46228f88140c0,22,36),(0x10e378faeb5f98,23,54),(0x49e008addccff0,24,36),(0x46831a1d244d38,24,55),(0x245be4a9721a74,25,52),(0x636f85f1c10e40,26,36),(0x1dbb02d1dd890,27,55),(0xe8f67a095df6c,29,29),(0x4eb900aac516b2,29,46),(0x23424e19a88366,29,47),(0x44a9919d3bd0c2,29,48),(0x7fde94a7d50c92,29,52),(0xbe7710f009754,29,55),(0xc9eda769e8d78,31,36),(0x6896e3568e358,31,48),(0x18097521c726dc,32,56),(0x696e4f879a74,33,39),(0x1685d290fe92c,33,40),(0x1cf81bd910f004,33,46),(0x7d6e702e20cea4,33,47),(0x17dc0e1c7ef338,33,48),(0x2061baf4bd983c,33,50),(0x450246dc268bc,33,54),(0x375d418cb58cd8,33,56),(0x6f8507643fac04,36,51),(0x4c029741a89b8,36,54),(0x1559144af18b6,39,46),(0x16caf047d4dd2,39,52),(0x3a8ba7a4954e0,40,45),(0x1665c5f23ca80,40,47),(0x1420a42fc0a46,40,54),(0x5a64d1b472753c,45,45),(0xc0ead1fe5e9da,45,56),(0x1d1d72b7752fce,46,46),(0x292d5136534a70,46,48),(0x30bb89d632e1e0,46,53),(0x8d369d04181edc,46,55),(0x76f2f1b293165c,47,54),(0x2f983201e0e318,48,48),(0x17906f9b7d8810,48,50),(0xb32354fd5c45b2,48,55),(0xf4abca5bdeaf0,50,53),(0x7f7d78c959d514,51,52),(0x179e171a6e68ab,51,53),(0x49294687477698,51,55),(0xc34225a0eec17e,52,55),(0xeccdfe4b2ccba8,52,56),(0x33cc032c83d3f1,53,53),(0x35d7f2beabce4e,53,55)]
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
theorem conclusion : AffineWireTree.Solves t6916 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6916

namespace W113Vega13.C00.N6918
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6918
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6918.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x2aac6,0x1002010100110,[.raw 2 0x1ff77d7 10 0x133020137020a020306]⟩,⟨2,50555,0x1002010101110,[.raw 2 0x1ff7757 8 0x132020137020a04]⟩,⟨2,0x37d81,0x1001010200110,[.raw 2 0x1f77fd7 14 0x13302013702240223020a02030a]⟩,⟨2,4236,0x10210100100,[.raw 2 0x3df77df 12 0x136020137020c0203020108]⟩,⟨2,0x46ca3,0x10120101100,[.raw 2 0x3ddf75f 8 0x12f02012e020b04]⟩,⟨2,1336,0x110010000211,[.raw 2 0x35f7ff5 10 0x130020134020c020606]⟩,⟨2,70662,0x200100110100,[.raw 2 0x3fdf5df 10 0x13102012c020c020306]⟩,⟨2,8860,0x1101201011011,[.raw 2 0x177dd75 12 0x137020c0203020108013602]⟩,⟨2,34679,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,77008,0x1211011001011,[.raw 2 0x1d75f75 10 0x12c020c020306013102]⟩,⟨2,7324,0x1011011020011,[.raw 2 0x1d75ff5 8 0x12e020a04012b02]⟩,⟨2,51858,0x1001101111200,[.raw 2 0x1f5d57f 10 0x134020c020606013002]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6918.length) := [(4038,0,0),(9668,0,1),(9421,0,2),(8675,0,3),(8673,0,4),(8375,0,5),(8868,0,6),(8540,0,7),(7856,0,8),(8329,0,9),(8819,0,10),(9053,0,11),(8649,0,12),(3539,1,1),(7369,1,2),(8624,1,3),(8587,1,4),(9057,1,5),(8316,1,6),(8860,1,7),(9950,1,8),(9265,1,9),(8435,1,10),(8087,1,11),(8695,1,12),(0x22c3c3,1,48),(0x103fef,1,56),(3763,2,2),(8614,2,3),(8545,2,4),(8942,2,5),(8368,2,6),(8863,2,7),(9755,2,8),(9317,2,9),(8548,2,10),(8209,2,11),(8722,2,12),(4346,3,3),(8689,3,4),(8681,3,5),(8685,3,6),(8675,3,7),(8699,3,8),(8667,3,9),(8718,3,10),(8695,3,11),(8658,3,12),(0x1613c3,3,15),(0x3d817,3,16),(0x9aea0,3,22),(0x15d75f,3,25),(0x19efc,3,30),(0x6cff1,3,32),(0x589c0,3,35),(4287,4,4),(8611,4,5),(8640,4,6),(8692,4,7),(8862,4,8),(8892,4,9),(8730,4,10),(8595,4,11),(8694,4,12),(4259,5,5),(8680,5,6),(8629,5,7),(8443,5,8),(8709,5,9),(8790,5,10),(8775,5,11),(8658,5,12),(4280,6,6),(8701,6,7),(9038,6,8),(8909,6,9),(8655,6,10),(8491,6,11),(8665,6,12),(4301,7,7),(8533,7,8),(8541,7,9),(8675,7,10),(8720,7,11),(8616,7,12),(3727,8,8),(7985,8,9),(8768,8,10),(9225,8,11),(8665,8,12),(3991,9,9),(8585,9,10),(8918,9,11),(8623,9,12),(84530,9,46),(4319,10,10),(8652,10,11),(8678,10,12),(0x6ec9e,10,36),(0x2b024,10,47),(4213,11,11),(8661,11,12),(4312,12,12),(0x151911,12,16),(21161,12,21),(0x2ce57,12,22),(0xfe2e9,12,23),(0x1366a0,12,25),(0x2d4ba,12,26),(0x83a7d,12,31),(0x636840,12,35),(0x4d2314,12,36),(27172,12,40),(6131,12,42),(0x304834,12,48),(0x5e69b,12,54),(14626,13,45),(0x8f727,13,46),(0x27f80,16,46),(0x26ec7,22,24),(0x224f2,22,43),(0x4c978,22,46),(0x331df,22,48),(55226,22,56),(0x26dc1,25,56),(3779,26,46),(0x30583,28,46),(0x236b0,29,46),(81974,29,56),(0x3acfb,32,36),(0x4928d,32,45),(0x13c236,33,36),(1965,33,40),(0x79671,33,56),(0x20f502,35,43),(0x12a817,35,45),(0x286ca3,35,47),(0x36272a,35,48),(0x124d5e,35,52),(0x5c9a3b,35,55),(0x33803c,35,56),(0x4a56ac,36,48),(0x7d5068,36,52),(0x332d16,36,54),(0x1415b2,36,55),(0x2efa51,36,56),(3669,39,45),(4315,39,48),(10772,39,52),(45280,40,47),(61113,40,55),(0x2e6a2,44,46),(0x16698c,44,47),(0x459a5,44,48),(28234,44,54),(0x5405a,44,55),(0x35911,45,46),(0x1970b,46,48),(0x24516,46,50),(0xd2e09,46,53),(69737,47,47),(0xa20b2,48,48),(0x957e1,48,50),(0x1187f9,51,56),(0xd3c3e,52,53),(0x53248,52,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(70534,![1,2,1,0,-2,1,-1,-1,2,0,-4,-1,0]),(1147,![16,-16,1,0,18,21,9,2,-9,-40,-14,1,0]),(1036,![25,-40,-33,0,-4,8,-10,5,36,18,-3,-16,0]),(72379,![1,2,-2,0,4,0,-2,-2,-1,1,-1,0,0])]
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
theorem conclusion : AffineWireTree.Solves t6918 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6918

namespace W113Vega13.C00.N6920
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6920
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6920.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,87790,0x100100121100,[.raw 2 0x37df75f 10 0x12b020139012e012c06]⟩,⟨2,53609,0x1002010100110,[.raw 2 0x1ff77d7 12 0x1330201390137012c020308]⟩,⟨2,34624,0x1002010101110,[.raw 2 0x1ff7757 10 0x1320201390137012c06]⟩,⟨2,0x2edce,0x1001010100120,[.raw 2 0x1f777df 8 0x133020138020604]⟩,⟨2,853,0x200100110100,[.raw 2 0x3fdf5df 10 0x13102012c020c020306]⟩,⟨2,0x22178,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,45170,0x110101011021,[.raw 2 0x35ddd7d 8 0x138020604013302]⟩,⟨2,19895,0x10210100100,[.raw 2 0x3df77df 14 0x13602013801370132020c02060a]⟩,⟨2,56292,0x1010210100100,[.raw 2 0x1df77df 14 0x136020c04013801370132020608]⟩,⟨2,98220,0x10120101100,[.raw 2 0x3ddf75f 8 0x12f02012e020b04]⟩,⟨2,36381,0x110101010201,[.raw 2 0x35dddfd 12 0x13901370130020608013202]⟩,⟨2,13522,0x110010000211,[.raw 2 0x35f7ff5 10 0x130020134020c020606]⟩,⟨2,0x1e4ba,0x110010001211,[.raw 2 0x35f7f75 14 0x130020304013901370133020608]⟩,⟨2,13362,0x1101001210011,[.raw 2 0x177ddf5 12 0x1370223020c020108012f02]⟩,⟨2,5136,0x1101001211011,[.raw 2 0x177dd75 16 0x138013701320223020c02060c013602]⟩,⟨2,41190,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,38275,0x1001101110200,[.raw 2 0x1f5d5ff 14 0x139013701330206080130020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6920.length) := [(1937,0,0),(2694,0,1),(2481,0,2),(3702,0,3),(4597,0,4),(3830,0,5),(3750,0,6),(4435,0,7),(3127,0,8),(4047,0,9),(4038,0,10),(1980,0,11),(2979,0,12),(1765,1,1),(4063,1,2),(3625,1,3),(3507,1,4),(4304,1,5),(3634,1,6),(2849,1,7),(4245,1,8),(3897,1,9),(2362,1,10),(3876,1,11),(3709,1,12),(2130,2,2),(3580,2,3),(3234,2,4),(3943,2,5),(3813,2,6),(2828,2,7),(4332,2,8),(3812,2,9),(2521,2,10),(4109,2,11),(3830,2,12),(0x401897,2,36),(1749,3,3),(3639,3,4),(3516,3,5),(3597,3,6),(3570,3,7),(3510,3,8),(3610,3,9),(0xd42e3,3,10),(3541,3,11),(3577,3,12),(0x1b6b6,3,13),(0x607bc,3,15),(0x6500b,3,30),(62047,3,40),(1433,4,4),(2464,4,5),(3247,4,6),(4332,4,7),(3388,4,8),(3355,4,9),(5007,4,10),(4033,4,11),(3483,4,12),(1256,5,5),(3384,5,6),(3655,5,7),(3878,5,8),(3294,5,9),(4376,5,10),(4690,5,11),(3940,5,12),(1530,6,6),(3001,6,7),(4089,6,8),(3243,6,9),(3462,6,10),(4492,6,11),(3844,6,12),(36345,6,38),(12013,6,39),(3770,6,40),(1743,7,7),(3561,7,8),(3455,7,9),(3771,7,10),(3351,7,11),(3454,7,12),(1512,8,8),(3310,8,9),(3319,8,10),(3589,8,11),(3730,8,12),(1435,9,9),(4091,9,10),(4185,9,11),(3794,9,12),(1587,10,10),(2196,10,11),(3101,10,12),(1325,11,11),(3500,11,12),(1814,12,12),(0x459fd,12,22),(0x72da79,12,35),(0x178825,12,36),(54125,12,39),(0x4d1316,12,46),(0x567f4,12,48),(0x27851a,12,50),(0xb7238,12,51),(0xea82c,12,53),(0x5b049,12,56),(0x512f1,14,35),(0xd6e20,14,36),(5543,14,39),(0x203f5,18,49),(0x41190,18,53),(10510,21,39),(0x39d70,21,43),(0x27c22,21,48),(1561,22,38),(412,22,39),(80186,22,43),(93554,22,46),(0x2184e,22,48),(0x48f59,24,36),(0x63f09,25,46),(0xacf1a,25,47),(85366,25,48),(0x73ff9,25,55),(0x78916,29,46),(16306,31,36),(0x1dacc5,35,46),(0x7a0cc,35,47),(0x43e4d6,35,50),(0x294f42,35,54),(0x471b96,35,55),(0x2303a,35,57),(0x4ad6e,36,43),(0xdaeb2,36,46),(0x28ed9e,36,47),(0x177d87,36,48),(0x26b255,36,55),(0x33e402,36,57),(19371,39,46),(38222,39,47),(5028,39,52),(79293,39,55),(43578,39,57),(23540,40,46),(33223,40,55),(91386,40,57),(0x27007,43,57),(0xaabaa,44,46),(0x4c90d,46,47),(0xb3609,47,50),(0xc75c4,47,53),(0x4b71c,51,51),(0x654c8,53,54),(0x4505d,53,57),(0x81499,55,56),(54850,55,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1393,![37,-14,-12,0,-36,-32,-10,27,0,9,40,21,0]),(75,![5,4,8,0,-5,-8,-25,-34,27,-17,-12,40,10]),(1283,![27,-11,17,0,13,35,-7,-11,-40,-35,-11,10,1]),(520,![11,34,17,0,-26,-32,1,10,-16,-27,40,24,11]),(442,![40,-29,-36,0,13,-11,-3,38,-24,10,39,-32,-13])]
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
theorem conclusion : AffineWireTree.Solves t6920 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6920

namespace W113Vega13.C00.N6921
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6921
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6921.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x2c1f2,0x1010100120,[.raw 2 0x3f777df 10 0x135020138020c020606]⟩,⟨2,0x32347,0x1001010100120,[.raw 2 0x1f777df 8 0x133020138020604]⟩,⟨2,0x21367,0x100100121100,[.raw 2 0x37df75f 8 0x12b02012e020a04]⟩,⟨2,5121,0x2010101110,[.raw 2 0x3ff7757 12 0x1350203040137020c020a06]⟩,⟨2,8614,0x1002010101110,[.raw 2 0x1ff7757 8 0x132020137020a04]⟩,⟨2,794,0x110101210001,[.raw 2 0x35dddfd 12 0x13702240223020a08013202]⟩,⟨2,0x327d1,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,12561,0x101201011011,[.raw 2 0x377dd75 29 0xa39053805340532052e0a240221041d02120211140314170136020c04]⟩,⟨2,22553,0x1101201010011,[.raw 2 0x177ddf5 29 0x53905380a3705330532052e0a240221041d02130211280c1919012f02]⟩,⟨2,68522,0x110101011021,[.raw 2 0x35ddd7d 8 0x138020604013302]⟩,⟨2,8372,0x1101001211011,[.raw 2 0x177dd75 27 0x5390a380a32052e1e230221021d04120211140c0a061417013602]⟩,⟨2,39130,0x101021010011,[.raw 2 0x377ddf5 29 0x1939053805340530052e052b0221042004190418060d1e17012f020c04]⟩,⟨2,28511,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,76621,0x110010000211,[.raw 2 0x35f7ff5 10 0x130020134020c020606]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6921.length) := [(4860,0,0),(9363,0,1),(9352,0,2),(9503,0,3),(9848,0,4),(9106,0,5),(9384,0,6),(9798,0,7),(9252,0,8),(9583,0,9),(10622,0,10),(9612,0,11),(9623,0,12),(4819,1,1),(9776,1,2),(9566,1,3),(9458,1,4),(9776,1,5),(9627,1,6),(9506,1,7),(9708,1,8),(9451,1,9),(8901,1,10),(9445,1,11),(9540,1,12),(4612,2,2),(9554,2,3),(9671,2,4),(9303,2,5),(9389,2,6),(9442,2,7),(9851,2,8),(9980,2,9),(9851,2,10),(9466,2,11),(9539,2,12),(0x2d8b8,2,35),(4817,3,3),(9505,3,4),(9618,3,5),(9553,3,6),(9561,3,7),(9622,3,8),(9597,3,9),(9581,3,10),(9581,3,11),(9580,3,12),(0xcb289,3,13),(0x6393f,3,15),(0xf8377,3,20),(39103,3,32),(0xf40a5,3,33),(51957,3,38),(10924,3,39),(0x32921f,3,56),(4763,4,4),(9530,4,5),(9703,4,6),(9723,4,7),(9273,4,8),(9416,4,9),(9693,4,10),(9710,4,11),(9636,4,12),(4708,5,5),(9419,5,6),(9453,5,7),(9969,5,8),(10034,5,9),(9801,5,10),(9470,5,11),(9595,5,12),(4719,6,6),(9462,6,7),(9777,6,8),(9771,6,9),(9785,6,10),(9511,6,11),(9528,6,12),(0x5c97d,6,32),(0x7b437,6,43),(0xc4276,6,49),(4768,7,7),(9435,7,8),(9480,7,9),(9853,7,10),(9582,7,11),(9495,7,12),(4923,8,8),(9552,8,9),(8699,8,10),(9552,8,11),(9569,8,12),(4617,9,9),(8680,9,10),(9589,9,11),(9532,9,12),(4870,10,10),(9860,10,11),(9547,10,12),(0x466e1,10,55),(4802,11,11),(9541,11,12),(4758,12,12),(0xb635c,12,16),(0x7cb5d,12,20),(0xb8996,12,21),(0x413f0,12,22),(0x6f23d,12,25),(0x8f2db,12,32),(0xcc28e,12,33),(0x16d63d,12,36),(0x69924,14,35),(0xbd2ef,14,36),(2150,14,39),(0x294a1,14,56),(0x7a1af,14,57),(84277,18,24),(4082,18,38),(0x1d1fa,18,46),(0x2e839,18,52),(0x32b1a,18,54),(31990,19,47),(0x98446,20,47),(6857,21,49),(1953,22,38),(79608,22,51),(0x291b9,22,54),(0x99358,22,57),(71025,23,54),(0x6672d,25,46),(0x3d5f5,25,47),(0x42218,25,52),(24229,26,54),(0x3ea79,28,54),(5321,29,38),(0x642a0,29,46),(0x52a18,32,36),(0x89235,32,47),(0x25257,32,55),(0x8d188,32,57),(0xfa780,35,35),(0x7534e,35,47),(0xa0a23,35,48),(0x1983b3,35,51),(0x4cc589,35,52),(0xc21e3,35,54),(0x2e688,35,55),(68194,36,38),(0x1f2300,36,46),(0x45c4f3,36,48),(0x4c2232,36,52),(0x103cbc,36,54),(45424,39,46),(2376,39,52),(62411,39,55),(90297,40,46),(3917,40,55),(0xb3fca,46,56),(0x13beba,46,57),(28131,47,49),(0x2e726,48,56),(0xb040b,52,57),(0xcb2e2,53,54),(0x1cbdf2,55,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1235,![24,-12,25,0,-9,24,16,5,-20,-32,-40,6,0]),(1140,![29,-19,-4,0,12,-10,-3,12,-27,-16,40,8,0]),(0x195ae,![0,4,2,0,-1,-3,2,0,1,-3,1,0,0])]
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
theorem conclusion : AffineWireTree.Solves t6921 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6921

namespace W113Vega13.C00.N6925
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6925
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6925.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0xdd21de5673767c8c1a8854a,0x1001010200110,[.raw 2 0x1f77fd7 25 0x1330205380a35053028241e2302210220021f0c1c02192815]⟩,⟨2,0x4457b014826d594ca382372,0x1002010100110,[.raw 2 0x1ff77d7 10 0x1330201350134012c06]⟩,⟨2,0x21692887dface50c484a12c,0x1001010100210,[.raw 2 0x1f777f7 12 0x13302013501340130020608]⟩,⟨2,0x6f3a40b1fadd7498e13ad64,0x100100110200,[.raw 2 0x37df5ff 12 0x131020136012f012e020608]⟩,⟨2,0xb647058fff61275ea12acf4,0x200100111100,[.raw 2 0x3fdf55f 10 0x12b0201350133012c06]⟩,⟨2,0x1a53defdf3154e30566ccaa,0x1200100111100,[.raw 2 0x1fdf55f 10 0x1350133012b06012c02]⟩,⟨2,0x1663849991877ddf157b9f8,0x100100121100,[.raw 2 0x37df75f 8 0x12b02012e020a04]⟩,⟨2,0x37dd409f84f27c275a3c78e,0x110101011201,[.raw 2 0x35ddd7d 12 0x13501340130020608013302]⟩,⟨2,0x6201e598054699c038c698e,0x1201101111000,[.raw 2 0x1f5d57f 29 0x1438053705350531052e01270a240420041d0213081204112d19013002]⟩,⟨2,0x8526f9f5c69f8b79c8bfac,0x110101020111,[.raw 2 0x35ddfd5 21 0xa31052e0a240821041d0415020f020e1911013802]⟩,⟨2,0x1d81ae8b842585ec5a5d210,0x1011010001211,[.raw 2 0x1d77f75 12 0x136012f012e060131020604]⟩,⟨2,0x1ca81cf13b7fe2ad2e6fe86,0x100101110200,[.raw 2 0x37dd5ff 12 0x1310206040136012f012e06]⟩,⟨2,0x2419980e467166d66c2f716,0x1010120110,[.raw 2 0x3f777d7 29 0x19381934233305311e30052f142e04210820041e081d06192d19013502]⟩,⟨2,0x5e82d78701a4756c9ea873a,0x210010000111,[.raw 2 0x3df7fd5 29 0x130021438053705350531052e01270a240420041d0213081204112d19]⟩,⟨2,0x80ed9b1318fd2efb9f17370,0x110020000111,[.raw 2 0x35fffd5 30 0x1300201e13801e12e01290e2701c8240a215a20281d3218018c1704bf15]⟩,⟨2,0x951a55769930e4d9a014d26,0x1001010121000,[.raw 2 0x1f7777f 21 0x138020a31052e0a240821041d0415020f020e1911]⟩,⟨2,0x65af0e99710e326447b4f40,0x1001020111000,[.raw 2 0x1f7f57f 34 0x13802643101e130642f02c52e112a0429042601fa245021322001aa1f321b06eb19]⟩,⟨2,0x9a6a52a6cf43a2f56669bda,0x10120101100,[.raw 2 0x3ddf75f 27 0x12f020a380f37193119302d2e0127061f021902180a120c0d4117]⟩,⟨2,0x13d7e7135e2872481335fcc,0x1101001012011,[.raw 2 0x177ddf5 6 0x13702012f02]⟩,⟨2,0x5106031e922d24a4cfb034e,0x112101011001,[.raw 2 0x35ddd7d 10 0x1350134012c06013302]⟩,⟨2,0x11ba6877987f564ef6a0c26,0x201010100110,[.raw 2 0x3f777d7 10 0x133012c012b06013502]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6925.length) := [(0xc19f8b92070775f24386644,0,25),(0x2cc4d95046978a1522563eba,13,55),(0x4a362e1ae6066adbc2c164c,14,29),(0x200590c40395e50da3cdc22,14,39),(0x689efc4db8e828993131016,14,44),(0x539ab1c47cb299dab397354,15,54),(0x379bfae19bd21c5ed95aa24,15,55),(0x76bab273cd91ffd31f18bec,15,56),(0x18fdefadf3dbd98f17129d7e,16,54),(0x3adb33af84f2227f6c8ba0,17,29),(0x383fddbb43f9b44ea4676088,17,35),(0x4ee366b63ec34ce7a246fdc,17,36),(0x210a774463e51dec635cbe6,17,54),(0x3ac57eb21957218c4d114bc,18,21),(0x5de201168b7ff1d885cc7b0,18,32),(0x1f183ef3b022d4b6ed4e56d2,18,53),(0x1fb2d0b7f35637582779a67a,19,52),(0x14696f33b18261941bd4804,19,53),(0x177b976cfb53d75e5c12dcca,20,52),(0x363f4d34178c559f5d47684,21,21),(0x275d27756158f6a28a2ea85c,21,36),(0xb4f7bbb047afdd05778b8c,21,47),(0x73d204fd15b48698df217d0,22,46),(0x6d1b16e4b93e838b469caa6,22,53),(0xa380a4a364127396bcd008,23,25),(0xbfc30785e8b434726efc748,23,35),(0x4ce6032e2e11c12979937d0,23,36),(0x3694c83a7a6f73a3b2cbdc8,24,29),(0x6e8b3c13ecb0a2fe2753c960,24,35),(0x7f9f47a7387348d7f9c96228,24,36),(0x2aa7fe72db0218ea484607c8,24,56),(0x256e1eed2c555b21b04f7b46,25,45),(0xd7c4d2d3e2610b37323ac2c,25,52),(0x2ac8938dee7e2e151bdedd2c,26,36),(0x15c32a4aa5462a5ea764bf5e,26,56),(0x8910b52c8e735d873ca0a5c,28,53),(0x1fc4fe2d023e40628b60a6c,29,29),(0x288f19e0601508be395e62,29,38),(0xa5e441be3352f4b1c6ffc0,29,39),(0x1f23e60eaa74733756263fe,29,40),(0x1423144117aaecd5bcfd0a98,29,46),(0x115eb9f07c2bef30d6172c5e,29,52),(0x98421989141f88cbd3f2020,29,56),(0x1eecaeee9fcc3111aebdd980,31,35),(0x9893620c765290d18a9b438,31,47),(0x206f4155d7dec441209e0842,31,48),(0x58dda530616d792126e81ac,31,51),(0x187ebfdc154a1b4af71e2c48,31,56),(0x3ab74bffdabc88db381b758,32,32),(0x8ed1e70730c60eaaf85fc60,32,43),(0x4520e6241c62209cbb66ef6,32,49),(0x927c253267feee41324cb128,33,36),(0x6bf6284fdbf1c6e67b564c,33,39),(0x3884cebef0a09c3647b46a4,36,38),(0xb77cf238011eaa1401351e0,36,39),(0xf8788bb38a9b1483999f8,36,42),(0x7e24d4e21194b86bad3df,39,39),(0x88186425d9293d7019303d8,39,46),(0x4689eabdfc0936abc66b48c,39,47),(0x4656b4f9e5266e7ecf71bfb,39,51),(0x5b146d85d1748ada2594060,39,52),(0x29bd74de9b3867174f52473,39,53),(0x6f7b364b6a6b1bcad7bed9d,40,47),(0x349d74b753610009ef1ad0,40,48),(0x2ec8ec4a6d8168ca6e4ab78,40,53),(0x4798c8bd11b670585e62d9,40,56),(0x3b96b0112b8a289044915,42,47),(0xc50e51530b4a8fdf878c5db,44,48),(0x86b313075149f8b525cafbd,45,45),(0x14f1b0c44142596641730cd5,48,56),(0x9b2113d7eeea2bf1436c09d,54,55)]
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
theorem conclusion : AffineWireTree.Solves t6925 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6925

namespace W113Vega13.C00.N6926
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6926
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6926.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,90949,0x1001010200110,[.raw 2 0x1f77fd7 23 0x133020a35052f052b0a241423021f021d041c02191413]⟩,⟨2,0x1d3fa,0x100100121100,[.raw 2 0x37df75f 8 0x12b02012e020a04]⟩,⟨2,26035,0x1200100111100,[.raw 2 0x1fdf55f 10 0x1350133012b06012c02]⟩,⟨2,75404,0x200100111100,[.raw 2 0x3fdf55f 10 0x12b0201350133012c06]⟩,⟨2,61354,0x1001010111002,[.raw 2 0x1f7757f 10 0x137012f012d06013802]⟩,⟨2,49497,0x110101011201,[.raw 2 0x35ddd7d 12 0x13501340130020608013302]⟩,⟨2,77832,0x1011011001211,[.raw 2 0x1d75f75 12 0x136012f012e020608013102]⟩,⟨2,87667,0x1002010100110,[.raw 2 0x1ff77d7 10 0x1330201350134012c06]⟩,⟨2,22741,0x1001010110002,[.raw 2 0x1f775ff 10 0x12d0201380137012f06]⟩,⟨2,90696,0x110101001112,[.raw 2 0x35ddf57 10 0x1380137012f06012d02]⟩,⟨2,0x19b92,0x10120101100,[.raw 2 0x3ddf75f 28 0x12f024b374b314b307d2e022803270a1f0a190a180a12140d01af17]⟩,⟨2,42284,0x10110201100,[.raw 2 0x3dd7f5f 23 0x12f020a37053605311e23022004190a13020e020d2813]⟩,⟨2,34412,0x1101021010011,[.raw 2 0x177ddf5 28 0x4b374b314b307d2e022803270a1f0a190a180a12140d01af17012f02]⟩,⟨2,89018,0x110010000211,[.raw 2 0x35f7ff5 12 0x13002013501340133020608]⟩,⟨2,8956,0x1011010001211,[.raw 2 0x1d77f75 12 0x136012f012e060131020604]⟩,⟨2,17976,0x1001101111200,[.raw 2 0x1f5d57f 12 0x13501340133020608013002]⟩,⟨2,15,0x1011011020011,[.raw 2 0x1d75ff5 8 0x12e020a04012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6926.length) := [(6289,0,0),(12501,0,1),(12807,0,2),(12671,0,3),(13030,0,4),(12959,0,5),(12461,0,6),(12565,0,7),(13028,0,8),(12591,0,9),(12510,0,10),(12633,0,11),(12801,0,12),(6478,1,1),(12838,1,2),(12848,1,3),(12429,1,4),(12650,1,5),(12990,1,6),(12854,1,7),(12649,1,8),(12802,1,9),(12889,1,10),(12900,1,11),(12661,1,12),(6374,2,2),(12763,2,3),(12608,2,4),(12649,2,5),(12878,2,6),(12810,2,7),(12603,2,8),(12793,2,9),(12865,2,10),(12790,2,11),(12639,2,12),(6859,3,3),(12560,3,4),(12659,3,5),(12692,3,6),(12999,3,7),(12059,3,8),(13194,3,9),(12825,3,10),(12810,3,11),(13275,3,12),(0x3611e,3,29),(13659,3,48),(0x3611cb,3,53),(6547,4,4),(12941,4,5),(12531,4,6),(12572,4,7),(12873,4,8),(12621,4,9),(12554,4,10),(12529,4,11),(12650,4,12),(6394,5,5),(12542,5,6),(12713,5,7),(12656,5,8),(12720,5,9),(12583,5,10),(12634,5,11),(12869,5,12),(6496,6,6),(12698,6,7),(12895,6,8),(12710,6,9),(12853,6,10),(13044,6,11),(12648,6,12),(0x26326,6,29),(1299,6,39),(0xb0ea1,6,54),(6398,7,7),(12583,7,8),(12861,7,9),(12767,7,10),(12818,7,11),(13002,7,12),(6567,8,8),(12479,8,9),(12781,8,10),(12667,8,11),(12270,8,12),(6493,9,9),(12822,9,10),(12786,9,11),(13010,9,12),(6429,10,10),(12875,10,11),(12800,10,12),(0x87608,10,18),(0xcf09c,10,55),(6461,11,11),(12643,11,12),(6556,12,12),(87087,12,23),(0xc4b40,12,46),(0x105f10,12,50),(0x76498,12,55),(38111,13,55),(74095,14,29),(0x4cd5f,14,35),(0x133347,14,36),(16108,14,39),(0x381f7,16,47),(6048,16,52),(0x7b225,17,36),(43568,18,51),(15097,23,53),(13022,24,29),(0x156296,24,35),(0xb25e3,24,36),(0xc914a,24,47),(0x70a02,24,55),(27484,25,53),(0x657cb,29,46),(0x72175,29,47),(0x1ffb3,29,52),(0x6ff15,29,53),(0x2f846,31,54),(0x14bc57,32,36),(0x1171a6,34,46),(40519,34,52),(0x4f4e5,35,48),(0x19852c,36,47),(0x648d4,36,49),(0xe452c,36,51),(0x689ef,36,52),(83140,36,54),(10359,38,54),(60963,39,46),(24197,39,47),(71297,39,52),(23147,39,54),(12731,39,56),(20720,40,53),(6871,40,54),(0x58590,43,54),(0xe9dfa,44,46),(0x343a7,44,53),(0x2ca09,45,46),(99978,45,53),(71334,46,51),(1347,46,54),(0xea11d,46,55),(0x73dfa,47,48),(0xe9b46,48,54),(0x2da35,48,56),(0x223f6,49,54),(0x13a6ef,49,55),(0x22896,50,53),(0x5987a,51,52),(0x30503,51,54),(0x31c95,51,55),(0x1f529,54,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(823,![2,4,16,2,3,15,8,0,-25,-40,-14,14,2]),(72875,![4,-1,-3,0,-1,1,3,3,-3,0,2,-2,-3]),(362,![40,-13,-31,-3,-14,14,29,27,-30,3,20,-16,-32]),(707,![27,-30,-11,2,31,25,-40,1,-9,1,-22,-30,27]),(91867,![4,4,1,-1,-2,-4,-2,3,1,-3,1,-2,3]),(1548,![8,-5,-2,-40,11,1,1,-11,26,-19,-4,-4,-22])]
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
theorem conclusion : AffineWireTree.Solves t6926 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6926

namespace W113Vega13.C00.N6928
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6928
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6928.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x7a20ecda33a95dee,0x100100121100,[.raw 2 0x37df75f 8 0x12b02012e020a04]⟩,⟨2,0xceb4e2441aedcd26,0x1001010100210,[.raw 2 0x1f777f7 12 0x13302013501340130020608]⟩,⟨2,0x1d9c6e20df6804534,0x1002010100110,[.raw 2 0x1ff77d7 10 0x1330201350134012c06]⟩,⟨2,0xe8da7754f34a9f3e,0x1001010200110,[.raw 2 0x1f77fd7 23 0x133020a35052f052b0a241423021f021d041c02191413]⟩,⟨2,0x30ad4b7e9cbee8222,0x110010000211,[.raw 2 0x35f7ff5 12 0x13002013501340133020608]⟩,⟨2,0x1cfec3bc54103c776,0x1011011000211,[.raw 2 0x1d75ff5 12 0x1370136012e020608012b02]⟩,⟨2,0x1acb79344bc6cfd70,0x200100111100,[.raw 2 0x3fdf55f 10 0x12b0201350133012c06]⟩,⟨2,0xa06ef761a53104ca,0x110101011201,[.raw 2 0x35ddd7d 12 0x13501340130020608013302]⟩,⟨2,0x70edb9d415c848aa,0x1010010201110,[.raw 2 0x1df7f57 23 0x138020537053405310530052c021d021906120a060f13]⟩,⟨2,0x24024e115a6bfe5d0,0x10120101100,[.raw 2 0x3ddf75f 8 0x12f02012e020b04]⟩,⟨2,0x52e27019c8944f4c,0x1001101111200,[.raw 2 0x1f5d57f 12 0x13501340133020608013002]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6928.length) := [(0xde1ca6b1dae0563c4,3,13),(0x99523e4fcb284b0b0,3,22),(0x4853671254e88f370,3,26),(0x8aaf75345eeee8e78,3,29),(0xc4caedee660a7756,3,41),(0x183df9e48b913e304,3,45),(0xb95b2f664d3ab90,3,48),(0xd896760cdd37df76c,6,6),(0x47732ba3e033be800,6,35),(0xfcd1d7cbbe38c300,6,39),(0x5b6f6d6e6c46ca90a,13,46),(0xf26d89af67ee550c,14,25),(0x167b77c563c8cec0c,15,36),(0xc469b13df026c6c8,16,52),(0x356f200e3f77aa2b0,16,53),(0x14a3603466d3b6ee6,17,51),(0x3163c99e49fa8a70a,17,56),(0x7820f152750d16d0,18,18),(0x13b64176a2c3c0ac,18,40),(0x2e71e82655f5b8cdc,18,45),(0x13bf84f811166df20,22,47),(0x4c162ccc8ed9d54c6,22,48),(0x9ff0f066f5bf2eac,22,53),(0x17d032dc80894d79c,24,29),(0xe9f1b89de893f2a04,24,36),(0x146a2450de78b7e4a,24,52),(0xa3b6d5ca82bf4c710,24,56),(0x2ff6a2af47e6e97d4,25,31),(0x274f2292d6c8146ac,25,46),(0xa4cc24a265bf11d2,25,47),(0x41d01701dd269e416,25,48),(0x3a86eeb4bd2298474,25,53),(0x769ee398fa093cae2,25,55),(0x5b9ad092e29f3bb2e,28,46),(0x693f72b501c3b508,29,29),(0x44856c864dfb6d8c,29,36),(0x10f3f3818c20ac06,29,39),(0x826e8ea0e59fea362,29,46),(0xf579b8bb68c98190,29,47),(0x91ce2e0dd59036b8,29,52),(0x1cf09673c15aead34,30,53),(0x425468abdc79bc5ec,31,36),(0x2367cb2751ed9cf38,31,44),(0x12c4e599d84bd02da,31,55),(0x3a48d603eb048f272,31,56),(0x9dea698065cdcd0a0,33,36),(0x1d868b2ea05adebe0,35,48),(0x97a5e896402ccb38,36,38),(0xb0e69e45b05097708,36,48),(0x29e6de5a7aa74e51d6,36,54),(0x2c8dc4d1ad2dd3f704,36,55),(0x2746b5eb7f283b2,39,39),(0x32712e0789e294bf,39,46),(0x11646accea76eeed4,39,52),(0xfb2f77ca7cedc91,39,53),(0xbc4807ba1e42c30a,39,54),(0x2524a747b499dc67,40,46),(0xc01eb4e7fcc4feca,40,52),(0x3d61cf37e7cf7c86,40,54),(0xb69a21569758b6c,41,53),(0x97a1c69a4e7f2f707,43,49),(0x3f0d07bf5a355b79b,43,52),(0x8138f892941279aef,43,56),(0x33bf97ca7eb2108b6,44,47),(0xcdd2497d7fee5926f,44,53),(0x9d07b54808822e072,44,54),(0x1aadcfb511a0941d27,44,55),(0x5f7627708958616a3,45,45),(0x19817339bb0fad1c2e,46,50),(0x2e8066690ddc0213a,46,54),(0x6dd7b91ddecec2f5f,46,56),(0x9286264787e4fee78,47,47),(0x261efefbfc9b279d9,48,53),(0x14e2cdba7577a0525a,48,54),(0x35876dc638cc1190e,49,56),(0x395289a992e1da9d4,50,52),(0x1ee3d26c801d8cab7,50,54),(0x11cb23f32f6d035819,51,51),(0xd4107531f90dc84a,51,52),(0x49db84b057883f225,52,56),(0x5a23987ec99f24c72,53,56)]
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
theorem conclusion : AffineWireTree.Solves t6928 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6928

namespace W113Vega13.C00.N6929
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6929
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6929.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x343a3c481b46d3ee4,0x100100121100,[.raw 2 0x37df75f 8 0x12b02012e020a04]⟩,⟨2,0xf3a293fdd26d10aa,0x1002010100110,[.raw 2 0x1ff77d7 10 0x1330201350134012c06]⟩,⟨2,0x98b976893c4a2e592,0x1002010101110,[.raw 2 0x1ff7757 8 0x132020138020a04]⟩,⟨2,0xdfe429d477f88154,0x1001010200110,[.raw 2 0x1f77fd7 25 0x1330205380535052f01283c2446230a21021d0a1c0a033c15]⟩,⟨2,0x176fbdbbbb23c8456,0x1001010201110,[.raw 2 0x1f77f57 23 0x132020f370a350a300a2414230420061d041906121913]⟩,⟨2,0x27e8b174fa7ab22f8,0x1001010100210,[.raw 2 0x1f777f7 12 0x13302013501340130020608]⟩,⟨2,0xa3ec956c6e9a4b2a8,0x110101011201,[.raw 2 0x35ddd7d 12 0x13501340130020608013302]⟩,⟨2,0x3c90ac2d9b63501e8,0x1011011000211,[.raw 2 0x1d75ff5 12 0x1370136012e020608012b02]⟩,⟨2,0x7746b29f10e5f495c,0x200100111100,[.raw 2 0x3fdf55f 10 0x12b0201350133012c06]⟩,⟨2,0x71a991a6874e1cb54,0x10120101100,[.raw 2 0x3ddf75f 8 0x12f02012e020b04]⟩,⟨2,0x735f6d044ca04f23c,0x10210101100,[.raw 2 0x3df775f 12 0x12f02013801350133020108]⟩,⟨2,0x3ef0515f8a8ad4e,0x1101001211011,[.raw 2 0x177dd75 14 0x13801350132022302010a013702]⟩,⟨2,0x8529668a542355654,0x110010000211,[.raw 2 0x35f7ff5 12 0x13002013501340133020608]⟩,⟨2,0x10b2823a94f9e0cac,0x1011010000211,[.raw 2 0x1d77ff5 12 0x1370136012e06012b020604]⟩,⟨2,0x37dd07f01bfb0b728,0x1211011000011,[.raw 2 0x1d75ff5 10 0x1350133012c06012b02]⟩,⟨2,0x2a175338cb24fbb40,0x1011110002,[.raw 2 0x3f755ff 14 0x138012f012e0223080136022404]⟩,⟨2,0x53e2a611e6fb3366,0x1110100001112,[.raw 2 0x15dff57 14 0x1360224040138012f012e022308]⟩,⟨2,0x1820b90b3c6187000,0x1011011020011,[.raw 2 0x1d75ff5 8 0x12e020a04012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6929.length) := [(0x53c59ccffd581cc614,2,35),(0x4d5ac656a922551c80,3,13),(0x13a3f6729a4c14c8d0,3,15),(0x2cafdb8d41a07ea3e8,3,22),(0x28f0bf6000cb18a588,3,26),(0xa2dcc005fc4ca27b0,3,38),(0x50e6dfa103d1bd7cec,6,6),(0x4d1246187f831bce50,6,35),(0x4d882d35aba5d913c,6,44),(0x576dea15532dd4a1c6,10,56),(0xdd0aad65a2365fce8,13,46),(0x1c07b0efebc6801044,14,36),(0xce7369773cf845f44,17,35),(0x2dc78c8d5e99b363a,18,51),(0x4723c07ff9891d0d2,21,46),(0x1f6f7e323c08a7566,21,48),(0x187210d1b41df949a6,22,46),(0x2119f19265b23de9a2,22,48),(0x2c7141ed2e7e6e0e,22,53),(0x167b3406f68af56584,23,35),(0x3cc920fc549518583c,24,36),(0xb53e212a3e463a0e8,24,50),(0x1fa4e2a10b3cb72124,25,47),(0x13867c951369cfc34e,25,53),(0xff299c8ded095cf4,25,55),(0x5fe93e07edb3ca4ce,26,53),(0x169f2382f1d930a3a,28,46),(0x9d2e5e34f9a33d9e,29,39),(0x1fff19b8f2973b5558,29,46),(0x8ef1c166979b333de,29,47),(0x105add5ff739b1d810,29,53),(0x24c8297797ebc25f7c,29,56),(0x1f78520cca923e4a4c,31,35),(0x5cf63ee772473af9c,31,48),(0xb2e7eb0e36bdf5554,31,53),(0x1a0d9e82c955f30e78,32,35),(0x557118c47aa5985454,33,36),(0x8aa6db9dc915bcb72,33,48),(0x25b03c8ccee6b0aaa0,35,43),(0x269affe663d2270bcc,35,48),(0xc6b5480ccfafc73864,35,56),(0x64155ad0d40bcb2da,36,38),(0x4882014c279d43dad2,36,52),(0x2ac0b407a2c7972668,36,54),(0x48dabbb0d1b2f6c8b8,36,55),(0x1a335590ef73d346,39,39),(0x4bbc3661eb8a5f7b6,39,46),(0x345a16fb29e4472c1,39,52),(0x5830c976d71f52ae6,39,54),(0x3ade24e3875d404d0,39,55),(0xb1c56de5c55bce72,39,56),(0xe72f4ede585de60,40,46),(0x268453d43077034f,40,47),(0x75abea950a2800b9,40,53),(0x16d24babdb7ec975b,40,54),(0x192706cdbb9331114,40,55),(0x6249a78d72d37775,41,46),(0x16e39904b483985d2,42,53),(0x605140461b622b89a4,44,46),(0xb1b0a178cec1f1ecf,44,53),(0x10c66f305385410ee8,44,54),(0x776b6e29791a59038b,44,55),(0x2a807d334beee0d6ee,45,45),(0x2512cf45748d4cb28,45,50),(0x188a7f73e7affce5c7,46,54),(0x3ec1b15b0367583f32,47,47),(0x4eeb086ecadd1235f,48,48),(0xf2b1385e85716afb8,48,53),(0x287ef32c35d7409673,48,54),(0x1979cc1f63b5fbea7c,49,51),(0x1a19be4977ceb3e3aa,50,52),(0x4a15b7978a844f629,50,54),(0x3e789927fb45f97ea1,51,51),(0x3b5337d7102684656,53,56)]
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
theorem conclusion : AffineWireTree.Solves t6929 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6929

namespace W113Vega13.C00.N6930
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6930
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6930.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x28d7d,0x1001010200110,[.raw 2 0x1f77fd7 21 0x1330205360a350a2414230a220221021f061c1911]⟩,⟨2,67425,0x1002010100110,[.raw 2 0x1ff77d7 10 0x1330201350134012c06]⟩,⟨2,60778,0x1001010100210,[.raw 2 0x1f777f7 12 0x13302013501340130020608]⟩,⟨2,16560,0x112101011001,[.raw 2 0x35ddd7d 10 0x1350134012c06013302]⟩,⟨2,0x192d8,0x110101011201,[.raw 2 0x35ddd7d 12 0x13501340130020608013302]⟩,⟨2,38638,0x100100121100,[.raw 2 0x37df75f 8 0x12b02012e020a04]⟩,⟨2,538,0x200100111100,[.raw 2 0x3fdf55f 10 0x12b0201350133012c06]⟩,⟨2,2587,0x1000120111100,[.raw 2 0x1fdf55f 14 0x1350133012f012e012b0a012c02]⟩,⟨2,0x23d38,0x1200100111100,[.raw 2 0x1fdf55f 10 0x1350133012b06012c02]⟩,⟨2,98211,0x1001121111000,[.raw 2 0x1f5d57f 31 0x4b364b3532344b2e032807270a200a1d281932180a1701c803029319013002]⟩,⟨2,0x19cc9,0x10120101100,[.raw 2 0x3ddf75f 8 0x12f02012e020b04]⟩,⟨2,0x2254c,0x110020000111,[.raw 2 0x35fffd5 31 0x130024b364b3532344b2e032807270a200a1d281932180a1701c803029319]⟩,⟨2,51806,0x1211011000011,[.raw 2 0x1d75ff5 10 0x1350133012c06012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6930.length) := [(388,0,0),(2732,0,1),(2710,0,2),(2270,0,3),(1975,0,4),(3094,0,5),(2962,0,6),(2543,0,7),(2013,0,8),(3303,0,9),(1369,0,10),(1583,0,11),(2736,0,12),(0xf2291,0,54),(824,1,1),(832,1,2),(2420,1,3),(3791,1,4),(1594,1,5),(3358,1,6),(1569,1,7),(3999,1,8),(2821,1,9),(2380,1,10),(1997,1,11),(1486,1,12),(492,2,2),(2562,2,3),(3849,2,4),(2558,2,5),(3260,2,6),(1463,2,7),(3598,2,8),(2232,2,9),(2138,2,10),(2035,2,11),(2082,2,12),(1689,3,3),(2372,3,4),(2496,3,5),(2044,3,6),(2361,3,7),(2154,3,8),(2544,3,9),(2139,3,10),(2180,3,11),(0x1aa998,3,12),(0x19116,3,14),(0x1f277,3,22),(0x130b02,3,24),(0x1a7ea8,3,29),(0x130f5b,3,45),(0x8c2d1,3,46),(0x236e36,3,48),(64140,3,50),(0x143c9a,3,52),(0x123fef,3,53),(229,4,4),(1947,4,5),(1542,4,6),(3462,4,7),(1148,4,8),(1857,4,9),(3164,4,10),(2964,4,11),(2861,4,12),(1035,5,5),(2249,5,6),(2327,5,7),(2395,5,8),(740,5,9),(3745,5,10),(3415,5,11),(2240,5,12),(214,6,6),(2861,6,7),(1270,6,8),(2701,6,9),(2381,6,10),(2689,6,11),(2348,6,12),(737,7,7),(3461,7,8),(2619,7,9),(2099,7,10),(2136,7,11),(1921,7,12),(528,8,8),(2600,8,9),(1884,8,10),(2120,8,11),(3428,8,12),(595,9,9),(4126,9,10),(3418,9,11),(1392,9,12),(18,10,10),(914,10,11),(2865,10,12),(0xfdee9,10,18),(687,11,11),(2501,11,12),(1533,12,12),(88842,14,29),(0x23e29,14,34),(0x3ee59,14,35),(0x2454e,14,36),(0x222c6,14,54),(0x3d7be,16,46),(20488,18,32),(0x22358,18,35),(30,18,47),(10736,18,49),(8002,22,24),(0x36e70,22,54),(13400,23,53),(0x3333e,24,29),(0x1cd9a4,24,35),(0x90dc3,24,36),(0x41f78,25,53),(0x5f5f9,26,53),(49292,28,53),(0x3b887,29,46),(37726,29,48),(62568,30,53),(0x851aa,31,35),(0x6ee4f,31,53),(0x43240,31,54),(0x9eb72,32,36),(0x34295,32,53),(7777,33,39),(0xaca66,35,52),(0x114c93,35,53),(14704,36,38),(0x12a656,36,47),(0xb9660,36,48),(0xbab0c,36,49),(0x38dba3,36,52),(27436,39,46),(43147,39,47),(12940,39,48),(58186,39,52),(0x7c975,43,53),(0x29166,44,47),(0x327ac,44,48),(0xb1f06,46,54),(99376,47,53),(0x1a428d,48,50),(0x51868,50,50),(0x14dc75,50,52),(89576,52,53),(0x14a4d3,52,54),(0x30ee7,53,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(46396,![2,-1,2,-1,1,3,-1,-3,-3,-4,-3,3,0]),(288,![34,34,1,2,-18,-29,-2,40,-31,-30,13,7,10]),(6495,![11,-1,-9,-21,3,-8,9,-7,-5,3,8,12,-40]),(649,![5,3,2,40,2,-2,-7,-6,-17,17,0,5,-15]),(613,![10,17,-31,-9,33,-7,30,2,-22,26,-40,-13,17]),(752,![27,0,-8,0,9,-8,-40,3,2,13,2,0,0]),(213,![1,-15,-5,0,-15,-3,0,40,-2,-12,30,-23,11]),(1707,![6,40,22,0,-34,-34,-5,2,-4,-15,28,37,-15]),(340,![7,-39,24,0,-12,40,-22,-17,-25,-33,11,26,-2]),(1249,![27,-35,-35,0,27,-24,29,-22,40,-27,33,18,-32]),(43688,![3,-1,-2,1,1,-2,-3,4,-1,2,2,-3,1]),(5330,![4,-3,0,0,2,3,-4,-4,-2,0,-2,2,-2]),(411,![37,-28,4,-4,23,32,-40,-37,-20,-1,-18,17,-24]),(52512,![1,1,3,0,-4,-1,-2,1,-2,-3,4,3,0]),(429,![14,10,29,0,-36,-12,-23,11,-20,-33,40,34,-4])]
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
theorem conclusion : AffineWireTree.Solves t6930 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6930

namespace W113Vega13.C00.N6936
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6936
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6936.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x34cba,0x1001010101120,[.raw 2 0x1f7775f 17 0x132020a3705311e24061d0215020d190d]⟩,⟨2,63064,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,54238,0x1011010001211,[.raw 2 0x1d77f75 8 0x134020131020604]⟩,⟨2,68049,0x110101010021,[.raw 2 0x35dddfd 17 0xa3705311e24061d0215020d190d013202]⟩,⟨2,0x1d914,0x110101012001,[.raw 2 0x35dddfd 6 0x13302013202]⟩,⟨2,0x1e596,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,38368,0x10110201100,[.raw 2 0x3dd7f5f 17 0x12f020a360531142302150613020d190d]⟩,⟨2,14886,0x110121001110,[.raw 2 0x35ddf57 30 0x643801fa35642e0b27042602de2428216e1f281e461d461805d517012d02]⟩,⟨2,0x2c10c,0x210010001110,[.raw 2 0x3df7f57 27 0x138020f330531052e142d012a0220021d0613061206110a0c3217]⟩,⟨2,62353,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,56882,0x1000120111100,[.raw 2 0x1fdf55f 12 0x12f012e012b020c08012c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6936.length) := [(12623,0,0),(24224,0,1),(24908,0,2),(25827,0,3),(24874,0,4),(25014,0,5),(25281,0,6),(24944,0,7),(24133,0,8),(24702,0,9),(25110,0,10),(25087,0,11),(25274,0,12),(0x530f9,0,56),(12527,1,1),(24288,1,2),(25333,1,3),(24810,1,4),(23954,1,5),(24981,1,6),(25130,1,7),(25431,1,8),(25588,1,9),(24944,1,10),(25407,1,11),(24794,1,12),(12267,2,2),(25970,2,3),(25195,2,4),(24719,2,5),(25172,2,6),(25112,2,7),(24431,2,8),(24863,2,9),(24860,2,10),(25071,2,11),(25106,2,12),(0x1c301,2,39),(0x654e6,2,56),(11794,3,3),(25106,3,4),(25993,3,5),(24267,3,6),(24036,3,7),(24280,3,8),(23880,3,9),(24665,3,10),(24638,3,11),(24764,3,12),(0x16c54e,3,47),(11661,4,4),(24343,4,5),(26097,4,6),(24701,4,7),(25488,4,8),(25639,4,9),(26046,4,10),(25603,4,11),(25312,4,12),(12422,5,5),(26174,5,6),(25367,5,7),(25039,5,8),(25235,5,9),(25498,5,10),(24591,5,11),(25386,5,12),(11864,6,6),(24912,6,7),(24021,6,8),(23764,6,9),(23933,6,10),(23858,6,11),(24602,6,12),(0x33683,6,29),(0x105536,6,55),(0x1b4bd,6,56),(12510,7,7),(25432,7,8),(24848,7,9),(24846,7,10),(24117,7,11),(24766,7,12),(12720,8,8),(24954,8,9),(24147,8,10),(24177,8,11),(24395,8,12),(12259,9,9),(24134,9,10),(24462,9,11),(24382,9,12),(12039,10,10),(24473,10,11),(24660,10,12),(0x14cedf,10,36),(12944,11,11),(24617,11,12),(12456,12,12),(0xb4e7a,12,18),(0x2fff9,12,31),(0x3a11bf,12,36),(0x668a1,12,46),(36494,12,49),(0x4bdb75,12,50),(0x31e9b,12,54),(0x297c9,14,29),(0x1f5de,14,46),(0x2deba,14,52),(0x5caab,14,55),(83896,14,56),(0x1ba89,17,50),(83513,17,56),(0x40d30,18,32),(0x4fd37,18,52),(33608,21,36),(49676,21,46),(0x27b4d,21,53),(41247,21,56),(28764,22,49),(95244,24,25),(0xf6f6a,24,35),(0x51cee,24,36),(3683,24,39),(82137,24,50),(0x2521d,25,49),(0x30b9a,29,46),(76100,29,47),(58685,29,49),(0x1884c,31,56),(0x291799,32,36),(50293,32,44),(89043,32,45),(62227,32,50),(1868,33,39),(0x32ab6,33,45),(0xbbf05,35,49),(0x2205c5,35,50),(4720,36,38),(0x49fafe,36,46),(0x44a536,36,49),(0x50bf3e,36,52),(0x9e86b,36,56),(4055,39,46),(22717,39,47),(1604,39,49),(1035,39,50),(2157,39,52),(0xb5209,44,46),(0x9baeb,44,47),(0xb333f,45,50),(0x1abca0,45,52),(0x33387,45,55),(0x59780,46,51),(0x51f64,46,55),(0x87cf8,47,47),(0x261c3,47,50),(0x84bd4,47,52),(0x6b1ca,47,53),(0x4a047,47,55),(0x20189,47,56),(0x37975,49,50),(0x9e124,49,55),(0x2f658,50,56),(0xbb4f1,52,53),(0x411c8,52,56),(0xae016,53,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1357,![36,-30,19,25,2,22,19,-13,-40,-25,11,3,17]),(1247,![16,16,31,-40,-32,10,11,-22,15,-1,19,3,1]),(36,![7,15,8,-30,31,26,-40,-7,-17,-27,-27,-17,-13]),(416,![3,11,2,3,6,-22,-14,-22,-13,0,0,40,-3])]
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
theorem conclusion : AffineWireTree.Solves t6936 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6936

namespace W113Vega13.C00.N6937
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6937
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6937.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,29605,0x110101012001,[.raw 2 0x35dddfd 6 0x13302013202]⟩,⟨2,84040,0x110101010021,[.raw 2 0x35dddfd 17 0xa3705311e24061d0215020d190d013202]⟩,⟨2,73105,0x110101011002,[.raw 2 0x35ddd7f 10 0x1330201380132013006]⟩,⟨2,0x18d18,0x1001010102110,[.raw 2 0x1f777d7 6 0x13202013302]⟩,⟨2,0x20c67,0x1001010101120,[.raw 2 0x1f7775f 17 0x132020a3705311e24061d0215020d190d]⟩,⟨2,0x1c3e9,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,33691,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,98541,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,49859,0x1000120111100,[.raw 2 0x1fdf55f 12 0x12f012e012b020c08012c02]⟩,⟨2,13116,0x10120101100,[.raw 2 0x3ddf75f 28 0x12f024b364b314b307d2e022803270a1f0a190a180a12140d01af17]⟩,⟨2,38842,0x10110201100,[.raw 2 0x3dd7f5f 17 0x12f020a360531142302150613020d190d]⟩,⟨2,18070,0x110121001110,[.raw 2 0x35ddf57 24 0x3c23504290b2702de2428216e1f461d6e1805d511012d02]⟩,⟨2,0x21e41,0x110010000112,[.raw 2 0x35f7fd7 10 0x1300201380136012f06]⟩,⟨2,27435,0x110010001112,[.raw 2 0x35f7f57 10 0x1360130012f06013802]⟩,⟨2,21113,0x110010201110,[.raw 2 0x35f7f57 8 0x135022204013802]⟩,⟨2,22174,0x1011010001211,[.raw 2 0x1d77f75 10 0x1340201380135013106]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6937.length) := [(7224,0,0),(14782,0,1),(14672,0,2),(14657,0,3),(14452,0,4),(14471,0,5),(14276,0,6),(14395,0,7),(14115,0,8),(14749,0,9),(14414,0,10),(14765,0,11),(14171,0,12),(7121,1,1),(14330,1,2),(14299,1,3),(14840,1,4),(14503,1,5),(14608,1,6),(14397,1,7),(14663,1,8),(14335,1,9),(14466,1,10),(14431,1,11),(14702,1,12),(7140,2,2),(14404,2,3),(14739,2,4),(14422,2,5),(14586,2,6),(14541,2,7),(14810,2,8),(14421,2,9),(14498,2,10),(14371,2,11),(14725,2,12),(65380,2,50),(7071,3,3),(14650,3,4),(14518,3,5),(14671,3,6),(14401,3,7),(14977,3,8),(14358,3,9),(14509,3,10),(14450,3,11),(14744,3,12),(0x222a98,3,47),(6850,4,4),(14192,4,5),(14872,4,6),(15228,4,7),(14473,4,8),(14435,4,9),(15188,4,10),(14191,4,11),(14782,4,12),(7140,5,5),(14778,5,6),(15014,5,7),(14861,5,8),(14438,5,9),(14957,5,10),(14153,5,11),(14831,5,12),(7022,6,6),(14003,6,7),(14223,6,8),(14794,6,9),(13966,6,10),(14971,6,11),(14018,6,12),(0x84d76,6,55),(6802,7,7),(14347,7,8),(14787,7,9),(13653,7,10),(15104,7,11),(14033,7,12),(6956,8,8),(14691,8,9),(14246,8,10),(14918,8,11),(14100,8,12),(7102,9,9),(14846,9,10),(14183,9,11),(14878,9,12),(6829,10,10),(15105,10,11),(14002,10,12),(0x2648b6,10,36),(6992,11,11),(14977,11,12),(6947,12,12),(0x2429f,12,17),(0x1f90f,12,18),(0x7e78d,12,31),(0x1bbb99,12,36),(0x3f716e,12,50),(0xb9fbd,12,51),(0x8975b,12,53),(0x2d58bb,12,54),(33687,14,29),(11527,14,39),(17559,14,50),(0x41140,14,55),(65291,17,35),(6334,17,39),(89171,17,55),(55676,18,29),(0x1b6fe,18,32),(0x70754,18,55),(0x4069b,21,48),(0x3baef,21,53),(0x19818,24,25),(0xb7663,24,35),(0x7d155,24,36),(10948,24,39),(0x21d3e,24,45),(0x4c052,24,55),(44303,25,50),(10108,29,39),(0x75a6d,29,46),(0x4a899,29,53),(0x1eb08,31,55),(0x1fa413,32,36),(64073,32,45),(0x50444,32,48),(65507,33,45),(0x467ad,35,49),(0x1547ab,35,50),(0x3820a7,36,46),(8543,36,47),(0x3794d4,36,49),(0x40a96f,36,52),(11447,38,50),(76812,39,47),(35752,39,49),(70187,39,52),(94229,39,56),(8238,40,47),(0xaf338,44,46),(47714,44,49),(0x5373b,45,50),(0x1cd231,45,52),(0x20c6c1,45,56),(0x31bf8,46,46),(0x7ddec,46,47),(0x11c84f,47,51),(0x21d4f,47,55),(0x54323,47,56),(0x6f925,48,49),(0x12a85b,48,52),(0x2d39b,48,53),(0x5656c,49,50),(69629,49,54),(57337,49,55),(0x734b7,50,50),(0xba90a,50,53),(0x3d921,52,53),(517,55,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1355,![18,-23,7,11,9,22,7,-1,-40,-29,5,1,13]),(883,![4,16,31,-40,-25,16,17,-18,-1,-9,8,10,-9]),(222,![16,-5,-8,-8,-24,-23,31,39,24,-21,40,-34,32]),(876,![25,-27,-24,-40,39,5,6,-30,37,-10,-21,1,23])]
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
theorem conclusion : AffineWireTree.Solves t6937 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6937

namespace W113Vega13.C00.N6938
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6938
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6938.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x1404d4ec3edaf0,0x1001010102110,[.raw 2 0x1f777d7 6 0x13202013302]⟩,⟨2,0x2c3a9e5a54cea,0x110201011001,[.raw 2 0x35fdd7d 36 0x1330201e13702f73201963119307d2e042a01270390245a1d0a190a153214320c048d1b]⟩,⟨2,0x4736dae0ffa98,0x110101012001,[.raw 2 0x35dddfd 6 0x13302013202]⟩,⟨2,0x1ae8317d9c682,0x110101021001,[.raw 2 0x35ddf7d 12 0x1330201320131012e020a08]⟩,⟨2,0xee126d5dc0af2,0x10120101100,[.raw 2 0x3ddf75f 28 0x12f024b364b314b307d2e022803270a1f0a190a180a12140d01af17]⟩,⟨2,0x4695a31c005f6,0x1001020110001,[.raw 2 0x1f7f5fd 24 0x12d0203c23504290b2702de2428216e1f461d6e1805d511]⟩,⟨2,0x8799c78a73216,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0xb1e1a81d7138,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x7ecffabe41774,0x110121001110,[.raw 2 0x35ddf57 24 0x3c23504290b2702de2428216e1f461d6e1805d511012d02]⟩,⟨2,0x568d9b1cce18,0x100100121100,[.raw 2 0x37df75f 8 0x12b02012e020a04]⟩,⟨2,0x7078d46ad7372,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x48d9c7567a27a,0x1011010001211,[.raw 2 0x1d77f75 8 0x134020131020604]⟩,⟨2,0x10ec6dcd6a55a,0x100101110200,[.raw 2 0x37dd5ff 8 0x131020604013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6938.length) := [(0x7d395b621d4858,2,35),(0x7e8e26fcd6fd0,6,14),(0x5a61012251bdc6,10,54),(0x540f5bfeeb4872,10,55),(0x519c2a1d6063fc,12,31),(0x2a0e220e997c4,12,33),(0x35e6eaeef21b06,12,43),(0xba157bb49935e0,12,46),(0x4221dc25eea808,12,47),(0xa7ff095ca7e3d0,12,51),(0x5b3784a3e965c8,12,52),(0xfa869f53d627ec,12,54),(0x2ca2c22813d210,12,55),(0xdbeab8b46a46c,13,50),(0x75052cee3f6a2,13,54),(0x1d6837e011b2bc,14,36),(0x595b89d15ace8,14,48),(0xaa67b6730ba4a,14,51),(0x29e8ee1a323370,17,35),(0x7374f64153e5c,18,32),(0x5af84925e8e9c,19,53),(0x39f165c10ca56,20,55),(0xae0f82da30f0,22,52),(0xdbf7f408e5134,22,55),(0x1e90c2d079f616,24,50),(0x82f336545e3ca,25,46),(0x6b96f1d2f322,25,53),(0x149c542e2b9dc,29,39),(0x3796848933618,29,44),(0x27b07afdd586bc,29,46),(0x14e6d1efc6e528,29,50),(0x5fd215e4bbefa,29,54),(0x2adc52fdb8c304,29,55),(0x1378407fcaab2,30,53),(0xb6257f8c6abd04,32,36),(0x4acbc4fccf88c,32,44),(0x11f06abac4a24e,32,48),(0x688908b67994,32,55),(0x121637e12b016a,33,48),(0x5485908d5f295c,35,46),(0x74747508d34030,35,49),(0xb5b09f45ba278c,35,51),(0x6ba0764e4937a4,35,53),(0x1b393da0cf526,35,54),(0xa9fd46cdf084b0,35,55),(0x3df0383396a0c0,36,46),(0xb9dd9001f79aee,36,49),(0x114bb9da9412b9e,36,52),(0x23b3cac43d494a,36,53),(0x13951250a5caef8,36,55),(0x22a1c615d2614,38,50),(0x166a0e859e7f5,39,46),(0x1aa21fdea66c0,39,49),(0x40b2195f10440,39,52),(0x204ab928f9f5e,39,53),(0xe457c5a403fb,39,54),(0x71493f0486733,39,55),(0x2369f77fed2b,40,52),(0x1f6142cb63519,41,53),(0x73a310b7a9d6f,44,49),(0x33021a49f4179c,44,52),(0x3353109110c65b,44,53),(0x5a8c575c2c8491,45,45),(0x1a1a4b2640588,45,47),(0x5320134e99cd55,45,52),(0x27812df745f925,46,48),(0x6ba14123a4ba66,47,51),(0xb226976445f8b,47,52),(0x130b2d7a173fac,48,49),(0x56458b0a3c9fde,48,52),(0x15a6b773e7484d,48,54),(0x2fe5110e207eaf,49,50),(0x23328331a3bbf,49,53),(0x205af053c30500,49,54),(0x57a6dae2522671,50,50),(0x2df8ed295211f5,50,52),(0x9ad0f5c34fde98,51,51),(0x2e16a7266115f4,51,53),(0x6b30947c792f82,51,55)]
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
theorem conclusion : AffineWireTree.Solves t6938 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6938

namespace W113Vega13.C00.N6941
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6941
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6941.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x12ddf020,0x1001010102110,[.raw 2 0x1f777d7 6 0x13202013302]⟩,⟨2,0xcf0a51,0x110101021001,[.raw 2 0x35ddf7d 25 0x13302053805370a320a31052e0220021d02190218020d0f15]⟩,⟨2,0x2c9dfb7,0x100100111200,[.raw 2 0x37df57f 8 0x12b020138020604]⟩,⟨2,0x1e0d4c0,0x1011011000211,[.raw 2 0x1d75ff5 8 0x138020604012b02]⟩,⟨2,0x445423c,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13802012b020604]⟩,⟨2,0xe1ddf72,0x110121001110,[.raw 2 0x35ddf57 24 0x3c23504290b2702de2428216e1f461d6e1805d511012d02]⟩,⟨2,0x76b99e8,0x10120101100,[.raw 2 0x3ddf75f 8 0x12f02012e020b04]⟩,⟨2,0x9745f83,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6941.length) := [(0xa9cd1,0,0),(0x153563,0,1),(0x15375c,0,2),(0x153c78,0,3),(0x153809,0,4),(0x153a15,0,5),(0x15370e,0,6),(0x1538d1,0,7),(0x1531a3,0,8),(0x152e44,0,9),(0x1539bc,0,10),(0x1534fa,0,11),(0x29a840cd,0,12),(0xa9bae,1,1),(0x1536a2,1,2),(0x15375a,1,3),(0x153750,1,4),(0x153411,1,5),(0x1537e1,1,6),(0x153507,1,7),(0x1538a2,1,8),(0x153a53,1,9),(0x15369f,1,10),(0x153841,1,11),(0x15395f,1,12),(0xa9b4b,2,2),(0x153742,2,3),(0x1538ab,2,4),(0x15350d,2,5),(0x1535ca,2,6),(0x15354d,2,7),(0x15382b,2,8),(0x1537ef,2,9),(0x15362f,2,10),(0x1537a2,2,11),(0x153761,2,12),(0xa99aa,3,3),(0x153d29,3,4),(0x1536d0,3,5),(0x1530d5,3,6),(0x1534af,3,7),(0x153303,3,8),(0x1536eb,3,9),(0x15333b,3,10),(0x153666,3,11),(0x133dc0757,3,12),(0x40aca44d,3,45),(0x51f4162e,3,49),(0x1a18466,3,53),(0xa9c9b,4,4),(0x153643,4,5),(0x1535d4,4,6),(0x15365e,4,7),(0x1533de,4,8),(0x15318b,4,9),(0x153805,4,10),(0x1537a9,4,11),(0x153587,4,12),(0xa9d47,5,5),(0x153446,5,6),(0x1539be,5,7),(0x15356f,5,8),(0x153574,5,9),(0x153858,5,10),(0x1532b3,5,11),(0x153569,5,12),(0xa9b74,6,6),(0x1537af,6,7),(0x15369c,6,8),(0x153ca4,6,9),(0x1536b4,6,10),(0x1536d4,6,11),(0xbf61fb77,6,12),(0x2535f6ae,6,48),(0xa9c15,7,7),(0x1535de,7,8),(0x1534e0,7,9),(0x15381a,7,10),(0x153451,7,11),(0x1535e4,7,12),(0xa9ede,8,8),(0x153be0,8,9),(0x1533d9,8,10),(0x15397b,8,11),(0x153690,8,12),(0xa9fef,9,9),(0x153386,9,10),(0x153a5c,9,11),(0x153c17,9,12),(0x1dc7e8f9,9,36),(0xa9b8e,10,10),(0x1535c4,10,11),(0x1534ac,10,12),(0xa9d11,11,11),(0x1538ad,11,12),(0xa9d99,12,12),(0x35e5213,12,29),(0x21307a83,12,31),(0xbd8f891,12,44),(0xbce2982c,12,51),(0x4b0e5ea1,12,52),(0x18652d7a,13,50),(0xd5ca4a5,14,29),(0x20af2325,14,34),(0x189191ca,14,44),(0x1fb09fce,14,55),(0x4fb9b738,17,36),(0xaa02c68,17,48),(0x194eb3d,18,29),(0x2cd752,18,32),(0x2a5b2e,18,39),(0x2c4abd8d,18,51),(0x3797a62,18,53),(0xc9b48f7,18,54),(0x12c17d35,18,56),(0x6374f07,24,29),(0x34907c8,24,44),(0xcccfc35,24,48),(0xf84b9c,24,50),(0x220a126a,24,55),(0x1a740559,29,46),(0xc760e6,29,49),(0x2044a96b,29,53),(0x15c34fa3,29,54),(0x123b96b,31,39),(0xadc4992,31,55),(0xf96e914,32,48),(0x8f5b4dc,33,48),(0x19206ac9,34,53),(0xcba9d77,34,54),(0x4ed1fd78,35,36),(0x9b8b9d1,35,46),(0xb17428fe,36,49),(0xec4e586b,36,51),(0x685071c8,36,53),(0x2dcbd8d8,36,54),(0x1ed696008,36,56),(0x211e93d,39,46),(0x451d752,39,50),(0xc9b9ae5,44,46),(0x106504d3,44,50),(0x193a2de3,44,54),(0x40da8e04,44,56),(0x211979c2,45,50),(0x2862f00a,45,52),(0x10c3ffe2,46,48),(0x4299866f,46,55),(0x2b9ba198,48,51),(0x361cf491,48,52),(0x1c2e181a,48,53),(0x6872b2d,48,56),(0x27d2b971,49,50),(0x58bebbe8,49,55),(0x198785c1,50,50),(0x9142badb,50,56),(0x80a9c238,51,53),(0x4e1528f7,51,54),(0x24d211c7,53,55),(0x14c0f9c4,54,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0xfe254,![29,-28,-13,18,17,-3,-40,15,-10,2,20,-27,-2]),(0xb4f89,![19,13,-12,-35,3,-11,16,13,-40,14,5,-7,18]),(0xa72d6,![40,-21,-11,9,27,6,-21,21,-38,-23,7,-26,-4]),(15269,![2,33,17,15,37,-40,-13,-17,-31,15,-25,24,26]),(20630,![35,-11,2,17,25,16,-25,2,-39,-40,9,-10,-11]),(0x5b802,![22,-22,-20,2,-24,4,-9,20,23,11,33,-40,5]),(0x21782b,![28,14,-16,-33,21,-19,-11,10,-30,40,-19,-12,28]),(83321,![10,-14,-5,-40,9,8,4,-19,16,-13,3,6,-6]),(0xea25f,![27,-17,-11,15,4,9,-24,26,-8,-24,23,-40,-18]),(0xc4f90,![0,1,-13,-40,-7,9,14,7,10,5,0,-21,1]),(0x11d850,![23,19,16,-34,18,-10,-27,0,-40,-6,-8,7,9]),(0x1e5ebb,![3,4,-10,18,-4,4,-6,13,-14,40,-13,-20,29])]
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
theorem conclusion : AffineWireTree.Solves t6941 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6941

namespace W113Vega13.C00.N6942
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6942
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6942.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x1aa9c2963ccaefa8f82,0x110101012001,[.raw 2 0x35dddfd 6 0x13302013202]⟩,⟨2,0x67f47550efffac232b6,0x1011010200111,[.raw 2 0x1d77fd5 24 0x19377d347d31192d012a04290a1d32163215029313013802]⟩,⟨2,0xababa7863f078aecc60,0x210010000111,[.raw 2 0x3df7fd5 10 0x130020138020c020906]⟩,⟨2,0x17b0f79e3c2fd2f92c8,0x1210010000111,[.raw 2 0x1df7fd5 10 0x130020c040138020904]⟩,⟨2,0x10ae620cb0ee6b2bed0c,0x1001010102110,[.raw 2 0x1f777d7 6 0x13202013302]⟩,⟨2,0x8795a899210415ca04,0x110020000111,[.raw 2 0x35fffd5 14 0x130020138012f012e020c02090a]⟩,⟨2,0xd5ae5e37d0591a8df8,0x1001010120110,[.raw 2 0x1f777d7 29 0x3737143446325a314b2e142d01260620161d04180615040d6919013302]⟩,⟨2,0x6c74ebf92f103452208,0x100100121100,[.raw 2 0x37df75f 8 0x12b02012e020a04]⟩,⟨2,0x5e163c6f80333320d26,0x110101021001,[.raw 2 0x35ddf7d 29 0x133023737143446325a314b2e142d01260620161d04180615040d6919]⟩,⟨2,0x195046bae6057dd66dc,0x110121010001,[.raw 2 0x35dddfd 24 0x64367d33643119307d2e042801271e1f1e0d01c813013202]⟩,⟨2,0x21daf5a53a0bd1746c8,0x210101011001,[.raw 2 0x3dddd7d 12 0x1330201320131012c020c08]⟩,⟨2,0x583c1f9e0aec0c9182e,0x1001020101110,[.raw 2 0x1f7f757 24 0x1320264367d33643119307d2e042801271e1f1e0d01c813]⟩,⟨2,0xfd15036eee385b30f88,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x4dbc799ca9f42019490,0x110121001110,[.raw 2 0x35ddf57 24 0x3c23504290b2702de2428216e1f461d6e1805d511012d02]⟩,⟨2,0x8040ba67e4fbc03de54,0x10120101100,[.raw 2 0x3ddf75f 8 0x12f02012e020b04]⟩,⟨2,0x17646fdb1be7a3fd5d8,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x67c14bdbc9e032a6190,0x1001121111000,[.raw 2 0x1f5d57f 14 0x138012f012e020c02090a013002]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6942.length) := [(0x19ab4cb2576136b572ac,12,17),(0xfd5bd23770c01146dfc,12,18),(0x39568067cc53cf72768c,12,31),(0x4cceef90a85f0b3bcb4,12,33),(0x62097c2cb15d7c29e6,12,42),(0xaa833bdd6a1705dfbe2,13,46),(0x1dbde1cbe88e5144ce0a,13,52),(0x85fced98ca94aced78,14,39),(0x1533f66db9cb15214930,14,53),(0x1a9864da1800b2edd106,14,56),(0x17ec998f7341dca6e71c,16,49),(0x4244575fdf90ad4ecc02,16,52),(0x4a14caa1ca74bcff288,17,19),(0x65febf5d96dbfa414c,17,21),(0x11a581f4994dc227174,17,39),(0x15bd9aee8e1276aca120,17,55),(0x7d32f4f3cb1dd50b894,18,32),(0xaea2e9d14e37bc6f884,18,49),(0x42010c2d73f1ad44648,19,24),(0x310004cb5029cfa4bc4,20,50),(0x1276026359601e6711bc,21,36),(0x1680cbb8f61e4cc705c,21,54),(0x233722b1ce455151ac,22,24),(0x2463924059fccf23c1d6,22,45),(0x3549439a376ddcd5628,23,29),(0x14d098de6a42f19e2e56,23,54),(0x49bf727d1c56ca60fdc,23,55),(0xb50ddee84ab2594d05c,24,25),(0x3c9ff1767b02144b5ec,24,29),(0xa34854fc2f63b0d912c,24,48),(0x2512e2877ca0a2a31c2a,24,50),(0x1952665c9ce797e9c6e6,24,55),(0x33b58c7538afa5cda334,24,56),(0x85bf34bac290faaa38,25,29),(0x23096d981983c20604,25,46),(0x59b508f84bf1163676e,26,46),(0x19e309e8e0aaf7ace48,27,29),(0x30d4e112f15b998dc40,28,49),(0xc21ed39d2cb86e2b890,28,54),(0x157ee55397b4ae45748,29,29),(0x2f00138821dd64013d2,29,39),(0x1711a6f0768836eaa1f6,29,46),(0xa6c32db61d74dd10352,29,50),(0x89572d4f5ce9cd12824,30,49),(0x14ac6f66d8626c6e65c,31,36),(0x7b52ae9524ca0ec448c,31,46),(0x63b45f43fc99213b084,31,53),(0x6b55c1a807d3006ecc,31,54),(0x1d5ae2f08e42550a9f44,31,55),(0x274d6ed02413ecba37e0,32,36),(0x84590df1a169a2169b0,32,51),(0x18e761249ff6215ca836,32,56),(0x4549ee71438c144c19f4,33,36),(0xff7fd8a96ecd22886c,33,53),(0x1694af224ed5c37a006c,33,54),(0x6bcb89337ddc17436a0,36,38),(0xee5ba86af247614036,36,39),(0xb7ed1a27ca165d6ac4,38,56),(0x218a98982fb0011fad1,39,46),(0x11b948d836126d9ac2b,39,49),(0x2a0a264bfc26dc2f0e5,39,50),(0x1347c25fb75d76deb66,39,52),(0x35e64b4942fa92c5d42,39,54),(0x7ee3ee5042f5b3c025,40,49),(0x6c660b432410d81cb5b,40,51),(0x14b03f53ac380e8b862,40,52),(0x4795b80bd060c78e0b5,41,46),(0x147eb7f3fd3c38c67d6,41,49),(0x1426d4c93d70a02531c,41,52),(0x1124e28f64de1fb55a5,42,54),(0x89608f1e25f1e240b87,45,45),(0x39b61e9f78cb7c4de2ed,47,54),(0x1b86ba86936f699bcfea,48,48),(0x171b71835bc225ac091c,48,53),(0x149aa503610e3e750fdf,49,56)]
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
theorem conclusion : AffineWireTree.Solves t6942 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6942

namespace W113Vega13.C00.N6943
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6943
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6943.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x7c940ea596e8da8410,0x110101012001,[.raw 2 0x35dddfd 6 0x13302013202]⟩,⟨2,0x7dc0d0ea7428fe194c,0x1002010101110,[.raw 2 0x1ff7757 8 0x132020137020a04]⟩,⟨2,0x1b3760530722022bb2,0x1001010102110,[.raw 2 0x1f777d7 6 0x13202013302]⟩,⟨2,0x1c8cf0d6759f229a8a,0x110101021001,[.raw 2 0x35ddf7d 12 0x1330201320131012e020a08]⟩,⟨2,0x58e88be7e1de1b53b8,0x112101010001,[.raw 2 0x35dddfd 8 0x137020a04013202]⟩,⟨2,0x50d87d6f9599d06e4,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x5d68174ec62b5e5b7e,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x6db0f190e6f431c62e,0x1001020110001,[.raw 2 0x1f7f5fd 24 0x12d0203c23504290b2702de2428216e1f461d6e1805d511]⟩,⟨2,0xa02d9ff5691c0bb2a,0x100100110200,[.raw 2 0x37df5ff 8 0x131020134020604]⟩,⟨2,0x7d5291868dbe1ba8a,0x100101110200,[.raw 2 0x37dd5ff 8 0x131020604013402]⟩,⟨2,0x99513db3522a5b7eb2,0x10210101100,[.raw 2 0x3df775f 10 0x12f020137020c020106]⟩,⟨2,0x662ef9e156776b2dda,0x10120101100,[.raw 2 0x3ddf75f 23 0x12f02053705350532053105300f2e04120210040d1413]⟩,⟨2,0x3de6a6632a92c3140a,0x1011010001211,[.raw 2 0x1d77f75 8 0x134020131020604]⟩,⟨2,0x232b7159a14bdcd54c,0x110121001110,[.raw 2 0x35ddf57 24 0x3c23504290b2702de2428216e1f461d6e1805d511012d02]⟩,⟨2,0x1e8024fbebbd2058d6,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,0x4a84643e29b11ef05e,0x100101110002,[.raw 2 0x37dd5ff 10 0x1370224022306013402]⟩,⟨2,0x49d79cfbcc07a3f9cc,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6943.length) := [(0xb2857a3b9df73c4276,2,48),(0x3cd7f3c2bfa8081848,6,29),(0x32d26ba42329fecee4,12,15),(0xec14653d86db1dd368,12,16),(0x3281961bab52ee2dfd0,12,18),(0x13036914f30e97c080,12,23),(0x5323dd520e63c3c0874,12,33),(0x4ec14d427fb414a3ba,12,42),(0x54dee1704e7d29b08e,13,55),(0x454e0f2d449a6695f0,14,46),(0xe7010fc8219ff60456,14,51),(0xc8a32da3e8df1c2e1e,14,53),(0x5d5ed48a7cd21a3be0,16,55),(0x2708e67f08affb31f80,17,35),(0x219838fd939b0d57c8,18,24),(0x3bafaa959457d816b4,18,32),(0x137787f39c10fcccd6c,18,52),(0x5a8750d849308ba892,19,46),(0x8007f284a1d5b2f5e,21,48),(0x201fd390a6a10906366,22,46),(0x50920411f6b947e840,22,53),(0xa803e870fe261cfff0,22,54),(0x73a54e34fc613b90d0,22,55),(0xd2ca05acc82d18fda4,24,35),(0x29bae332a90db132b4c,24,36),(0x1cce5d87feac1b8d432,24,50),(0xfdeab72e671c0d9f56,25,46),(0x18832bf6409f625ae92,25,49),(0x324ce45b3ec7d5b438,26,35),(0x7dccb804801a2b3c56,26,53),(0x1318862b0ed5239c214,28,53),(0xa23685040b91f11824,28,55),(0x2d7802c19a7d994fb6c,29,36),(0xe52ca326bbf22db68,29,39),(0x251eaab76af380de9c,29,46),(0x2908e0ed790103d08e,29,54),(0x302fe2a97e9b4ded5f0,29,55),(0x74e89f77408317b23a,31,53),(0x3ce6765614331f8f88,31,54),(0x15251a00ea9eb7ecbcc,32,35),(0xa721c2b1186ebdf40ac,32,36),(0x35765f88a32616f39ee,32,55),(0x14687a9d4e61bc481b0,33,35),(0x9e11f57113f8109352,33,48),(0x2af1eed5fc0c2a9448,33,53),(0x5437a8dab9c8407c7b4,35,43),(0x50316d965d967792a4,35,55),(0x1887fe6a5aa70f5220,36,38),(0x4c208310fa0f598c3a8,36,49),(0xa21c0b75e62af135c4,36,54),(0x2cbfa97ae93534a21a,38,50),(0xd0733aefd55137e0b,39,46),(0x4b493e6b6438afd75,39,50),(0x2237acfcc1ed8c260c,39,54),(0x8900279f71e7a61ed,39,55),(0x20a1f65df23b904a0e,40,51),(0x7582338bec479f78c,40,52),(0x24a57af42d1323fbbc,40,53),(0xeb756d8e481b6ded9,40,54),(0x115a658bd00160a401,41,55),(0xf3b999a2f26d72fd,42,46),(0x1a8fb162d010718d7a6,44,46),(0x3af9080b6dbf8bee5de,44,54),(0x45a33ba6e08f1c930bf,45,45),(0x53c33df8c049df102d4,45,51),(0x1c5536b620e52e94a3d,47,47),(0x539f1494c9a472fae7,47,54),(0xfee715e74a26aff5e7,48,48),(0x26318b630e350f126db,48,52),(0x2bb81fe653bde5d715,48,53),(0x6ece3c838643f0269a,49,49),(0x3c148e1cdf8a498e9fa,49,50),(0x1596039f75bc5f6a17d,51,54),(0x154cab3bfd15460e429,52,53),(0xe786cdc12ad4d0c9a4,53,53)]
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
theorem conclusion : AffineWireTree.Solves t6943 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6943

namespace W113Vega13.C00.N6948
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6948
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6948.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 22 → CachedRows.Data := ![⟨2,0x1dd7b98a0b3295caac,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x196e2d8652fe816ee8,0x1011011020011,[.raw 2 0x1d75ff5 8 0x12e020a04012b02]⟩,⟨2,0x38f553195140a030b6,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x3f4c4065df40017d9a,0x100100111200,[.raw 2 0x37df57f 8 0x12b020136020604]⟩,⟨2,0x3dee395653391c4262,0x100100121100,[.raw 2 0x37df75f 8 0x12b02012e020a04]⟩,⟨2,0x3bac6ffbbc4e1ce132,0x1001010101120,[.raw 2 0x1f7775f 8 0x132020137022404]⟩,⟨2,0xe3b40eb60b9258188,0x1001010100112,[.raw 2 0x1f777d7 12 0x13501320130020608013302]⟩,⟨2,0x41f1ae645cabb23878,0x1001010102110,[.raw 2 0x1f777d7 6 0x13202013302]⟩,⟨2,0x3c2167aec82d7c8814,0x110101012001,[.raw 2 0x35dddfd 6 0x13302013202]⟩,⟨2,0x3848aca32c0d04c0,0x110101011002,[.raw 2 0x35ddd7f 12 0x13302013501320130020608]⟩,⟨2,0x355fe1b0c3ed0c3ca4,0x110101010021,[.raw 2 0x35dddfd 8 0x137022404013202]⟩,⟨2,0x4c411bd4cde8cd998,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,0x849ad0b7161e05eea,0x20110101100,[.raw 2 0x3fd775f 8 0x12f020137020c04]⟩,⟨2,0x27d52c09123c06e870,0x10120101100,[.raw 2 0x3ddf75f 28 0x12f024b384b314b307d2e022803270a1f0a190a180a12140d01af17]⟩,⟨2,0x11255a3596c99c26fa,0x10110201100,[.raw 2 0x3dd7f5f 17 0x12f020a380531142302150613020d190d]⟩,⟨2,0x2f2493bd505c6aa4e8,0x1000110121100,[.raw 2 0x1fd775f 12 0x12f012e012b020c08013702]⟩,⟨2,0x59b1ba833389cc2,0x1101001012011,[.raw 2 0x177ddf5 6 0x13802012f02]⟩,⟨2,0x17b7d393a1a40bf096,0x1101021010011,[.raw 2 0x177ddf5 28 0x4b384b314b307d2e022803270a1f0a190a180a12140d01af17012f02]⟩,⟨2,0x26b479c01d63652b62,0x1121001010011,[.raw 2 0x177ddf5 8 0x137020c04012f02]⟩,⟨2,0x1b0f17da1eef3b2bb8,0x1000120111100,[.raw 2 0x1fdf55f 12 0x12f012e012b020c08012c02]⟩,⟨2,0xaad9e65c6352b236ea,0x110010000112,[.raw 2 0x35f7fd7 12 0x13002013501330132020608]⟩,⟨2,0x30006d3df9d9ccdca,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13602012b020604]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6948.length) := [(0x1439fe34bb746a72ae,6,39),(0x2d5059b18d48cf23fe,13,46),(0x2451a0c2931ecb7c82,13,53),(0x42e0ef67389d08084a,13,56),(0x3d47de84bb6e89166c,14,35),(0xe885199b4249773568,14,50),(0x727fdd4b753884b110,15,56),(0x77d0d4353b2b4f813a,16,46),(0x67df200ba5d75b56e,16,50),(0xf843464997640b07f8,16,53),(0x556925cfb36b7555bc,16,57),(0x251e1804e548600c434,17,35),(0x3e2bb6f624410d02bdc,17,36),(0x29675370a39192e46,17,39),(0x9dda83854db0138c8,18,32),(0x1b5cca90f3cf7d27ace,18,55),(0x64852a8c8c40fd55a8,22,50),(0xaaa58f38104b4972f8,23,35),(0x4469f490c36897d1c8,23,55),(0x11fd71ddf454074ef8,24,35),(0x17806a6c32a913c4a74,24,36),(0xbb1654301dbfd91f6,24,51),(0xe41a5fa84f514acec6,25,46),(0x211367d645a5d84d662,25,47),(0x2e4fdbfd2ce5a20404,25,51),(0x1420e4d1f02b780e78e,25,53),(0xd8148d0c404cf3af8,25,57),(0xeb759b069aedb7d50,26,48),(0x13fca353655b7ba7bdc,26,50),(0x7332871adb664c4ecc,29,36),(0x13e58713d155849120,29,39),(0x17b80db1e5d2c0cbab8,29,44),(0xd889ef3c6bed5441aa,29,46),(0x1f92c65d80cc681f96,29,49),(0xafd22530652f270cd8,30,57),(0x60134955ce983856c4,31,32),(0xc5cba962d8a4b72544,31,35),(0xc1de8972a972a37c4,31,55),(0x10b0d2a9e9b26d355b0,32,36),(0xe8303feb1ec265fbce,32,48),(0xa544670b21fe81172c,32,49),(0x2e9d56f09ff47539b44,33,36),(0x19e4d1fcdedcd14e124,35,57),(0x723189a2d6fb9866734,36,52),(0x3795c17835efb5d8cc,36,54),(0xab9c3431bca409d,38,51),(0x1d9aaf519a70205bc0,38,56),(0x1ed41368bb041ae536,39,47),(0x93c24f1267ac6357b,39,49),(0x31a8a22f4b58ce5eec,39,50),(0x648eb9f13cc4dbe0e,39,53),(0x1b750039fe302135e2,39,54),(0x7e01d8aaf5cc35d3d,40,46),(0x3648666894b15b0971,40,47),(0x2446c35c10b9b7218,40,51),(0x174d80ac56f95a126a,40,53),(0x23cc47895c3219077c,40,57),(0xd391ee69f47779d91,41,46),(0x224746e9ac114a6fd,41,47),(0x249ae6c75ca64b4c151,44,57),(0x4cf29f333b2784fa4d,45,45),(0x2337d09103720a19848,45,56),(0x1e33fcc6f900866eaf1,47,47),(0x2dac54259831fac8d21,48,49),(0x3a537766790427abb25,48,54),(0x3d82a917c4f8c1ca3be,48,57),(0xa2711b00708e1b17a9,49,49),(0x17bd0514874cf2f1482,51,53),(0x1b12b926dac283ab8aa,56,56),(0xfa2e847b5df6b5aa68,56,57)]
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
theorem conclusion : AffineWireTree.Solves t6948 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6948

namespace W113Vega13.C00.N6949
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6949
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6949.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x4a5e477,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x3e28355,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x28258a8,0x100100111200,[.raw 2 0x37df57f 8 0x12b020136020604]⟩,⟨2,0x678d51b,0x100100121100,[.raw 2 0x37df75f 8 0x12b02012e020a04]⟩,⟨2,0xa7d727e,0x1001010102110,[.raw 2 0x1f777d7 6 0x13202013302]⟩,⟨2,0x1aed3b5,0x1001010100112,[.raw 2 0x1f777d7 12 0x13501320130020608013302]⟩,⟨2,0x2d314f0,0x110101011002,[.raw 2 0x35ddd7f 12 0x13302013501320130020608]⟩,⟨2,0x3a50c7e,0x112101010001,[.raw 2 0x35dddfd 12 0x13901360133020608013202]⟩,⟨2,0x6663e5e,0x210010000111,[.raw 2 0x3df7fd5 14 0x13002013901330132020c02060a]⟩,⟨2,0x3f39d3c,0x110020000111,[.raw 2 0x35fffd5 18 0x13002013901330132012f012e020c02060e]⟩,⟨2,0x19691f0,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x3c3d791,0x20110101100,[.raw 2 0x3fd775f 8 0x12f020137020c04]⟩,⟨2,0x2060300,0x10110102100,[.raw 2 0x3dd77df 6 0x12f02013802]⟩,⟨2,0x414d25,0x1101201010011,[.raw 2 0x177ddf5 30 0x1b43864354b314b2e04270284242a1d0a1b0c180213200e028417012f02]⟩,⟨2,0x1b24c12,0x1001121110000,[.raw 2 0x1f5d5ff 18 0x139012f012e020c02060a01330132013006]⟩,⟨2,0x101306,0x1001121111000,[.raw 2 0x1f5d57f 18 0x13901330132012f012e020c02060e013002]⟩,⟨2,0x296891e,0x1011011020011,[.raw 2 0x1d75ff5 8 0x12e020a04012b02]⟩,⟨2,0x1176898,0x1000110121100,[.raw 2 0x1fd775f 12 0x12f012e012b020c08013702]⟩,⟨2,0x6e6c0,0x111001020011,[.raw 2 0x357dff5 12 0x13702012f012e012b020c08]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6949.length) := [(0x7685c,0,0),(0xed089,0,1),(0xecf8b,0,2),(0xed0ce,0,3),(0xed275,0,4),(0xecee4,0,5),(0xeccd9,0,6),(0xed2dc,0,7),(0xed112,0,8),(0xed0d1,0,9),(0xed021,0,10),(0xed1a4,0,11),(0xecffa,0,12),(0x768b1,1,1),(0xed2d6,1,2),(0xed0c7,1,3),(0xece84,1,4),(0xed009,1,5),(0xed3bc,1,6),(0xed0bf,1,7),(0xecfa1,1,8),(0xecf5e,1,9),(0xed316,1,10),(0xed113,1,11),(0xed251,1,12),(0x6c3e2569,1,46),(0x7671b,2,2),(0xed09f,2,3),(0xecfca,2,4),(0xec9e4,2,5),(0xecd2c,2,6),(0xed4ef,2,7),(0xed3cd,2,8),(0xed3e5,2,9),(0xed3ee,2,10),(0xed263,2,11),(0xed1fd,2,12),(0xe9976e3f,2,36),(0x7685f,3,3),(0xed0e5,3,4),(0xed0b7,3,5),(0xed0bd,3,6),(0xed0ba,3,7),(0xed0d7,3,8),(0xed0cd,3,9),(0xed0cd,3,10),(0xed0d2,3,11),(0xed0d6,3,12),(0x76b3c,4,4),(0xed398,4,5),(0xecaf4,4,6),(0xed139,4,7),(0xece70,4,8),(0xece78,4,9),(0xecbac,4,10),(0xed103,4,11),(0xecdc3,4,12),(0x768b0,5,5),(0xecaff,5,6),(0xecf7d,5,7),(0xed8a4,5,8),(0xed8be,5,9),(0xecc45,5,10),(0xece6e,5,11),(0xeccf9,5,12),(0x76928,6,6),(0xed13d,6,7),(0xed988,6,8),(0xed96f,6,9),(0xed540,6,10),(0xecf69,6,11),(0xed25f,6,12),(0xe69f5b,6,39),(0x4990260d,6,57),(0x769b9,7,7),(0xeca0a,7,8),(0xec9e8,7,9),(0xed2c5,7,10),(0xed390,7,11),(0xed2cc,7,12),(0x767ae,8,8),(0xecf83,8,9),(0xecf56,8,10),(0xecdab,8,11),(0xed09c,8,12),(0x767ab,9,9),(0xecf5f,9,10),(0xecdc6,9,11),(0xed064,9,12),(0x76b70,10,10),(0xed263,10,11),(0xed4d3,10,12),(0x1a243c2f,10,46),(0x76955,11,11),(0xed224,11,12),(0x76965,12,12),(0x122b59ec,12,31),(0x35f44026,12,48),(0xe1359ab6,12,53),(0x544a10b,14,50),(0x3e34e78,15,50),(0x7b75e46,15,56),(0x1bc8d34f,17,50),(0x76acd98,18,32),(0xe81eb99,18,55),(0x1878ecd5,20,46),(0xb3b3cf1,20,47),(0x2109496,20,50),(0xfec4861,21,47),(0xf0d471,21,50),(0x2dc1c4d,22,46),(0x10b9ad21,22,47),(0x4b9efe6,23,47),(0x17b36e1,23,55),(0x44809389,24,35),(0x997f783,24,36),(0x55ac16c,24,50),(0x617004f,24,56),(0x13ffe8b4,25,46),(0xba41ee2,25,53),(0x6faaa3,29,39),(0xe97d576,31,35),(0x53824b61,32,36),(0x4e86bd3,32,53),(0x21599a3,33,39),(0x46b82f8,33,51),(0xa830d21,33,57),(0x78a19aaf,35,52),(0x13c6df64,35,56),(0x8a101c97,36,43),(0xc2f57e0,36,45),(0x9d5c7d3d,36,46),(0x465cf146,36,51),(0xe6e75171,36,52),(0x3799652c,36,53),(0x12d41550,36,54),(0xd8825f5,37,47),(0x1c9108c,39,53),(0x10edd8f,41,47),(0x35c1c276,44,46),(0xd62363c,44,47),(0x34340cf5,44,54),(0x47ea86ee,45,51),(0x1b10bfe8,46,51),(0x1796c632,46,52),(0x469b0ef,46,56),(0x194b36af,47,47),(0x38f6a541,47,54),(0x20212643,48,48),(0x11105e24,48,51),(0x66f843,48,52),(0x56f75bc,48,54),(0xee5c66,50,53),(0x26e4aa13,50,54),(0x52c7de90,51,51),(0x388a62c4,52,56),(0x6501263,53,57),(0x41e89748,54,56),(0x3a863b97,54,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x295aea3,![1,-1,3,0,0,4,4,-2,-4,-4,0,0,0]),(0x400da,![13,-9,32,0,-2,38,40,-22,-39,-39,-5,-3,4]),(0x27e0a,![14,-6,4,0,28,-12,-40,27,-30,-30,-8,18,-2]),(0x204978,![3,-16,-17,0,28,36,-18,-21,11,11,-40,-15,-24])]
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
theorem conclusion : AffineWireTree.Solves t6949 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6949

namespace W113Vega13.C00.N6952
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6952
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6952.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 32 → CachedRows.Data := ![⟨2,0xb588265dece6d36fa58ce,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,0x703bd776ef0402b091366,0x1200100110100,[.raw 2 0x1fdf5df 12 0x131020c0401330132012c06]⟩,⟨2,0xf8cc6801025f6c3835db0,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0xa42b1311f6f8d7dfe78ec,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0xe13b8097667412b6268b2,0x100100210100,[.raw 2 0x37dfddf 34 0x131027d3a32393237643503a933019632192f192c01280e2764236e19461602c51b]⟩,⟨2,0x17f7abb397c9bddeaddc86,0x100100211100,[.raw 2 0x37dfd5f 25 0x12b02643a1939193519330128042732230a1d141c1e196415]⟩,⟨2,0xe8587541015b45cc1ab10,0x1011011200011,[.raw 2 0x1d75ff5 25 0x643a1939193519330128042732230a1d141c1e196415012b02]⟩,⟨2,0x2739fc994684fe93c61200,0x20110101100,[.raw 2 0x3fd775f 8 0x12f020137020c04]⟩,⟨2,0x115ef21b688786ceeeca42,0x1000110121100,[.raw 2 0x1fd775f 12 0x12f012e012b020c08013702]⟩,⟨2,0x4258e3cfa397d70e86e4c,0x1020110100100,[.raw 2 0x1fd77df 12 0x138020c0401370133013206]⟩,⟨2,0x2c0eb7501f2213210121c6,0x1000110120100,[.raw 2 0x1fd77df 16 0x138012e012b020c0801370133013206]⟩,⟨2,0x3314f8e261e62767793ce6,0x1001010102110,[.raw 2 0x1f777d7 6 0x13202013302]⟩,⟨2,0x1e3941f0876069f64ba4d4,0x1001010101120,[.raw 2 0x1f7775f 8 0x132020137022404]⟩,⟨2,0x1fdf3abc26bb8b8ed4d41e,0x111021000011,[.raw 2 0x357dff5 12 0x12c02012f012e012b020c08]⟩,⟨2,0x10b35727f248af128a2ca0,0x1001010101210,[.raw 2 0x1f77777 31 0x132020f3a0a390a3805360a35233314310a2e02210420021d0411080e231b]⟩,⟨2,0x66f601d30456a06c722ec,0x110121000110,[.raw 2 0x35ddfd7 29 0xa3a053905380f330a3105300f2e052b0127021d0f1501330132012d06]⟩,⟨2,0x169fea8a76379389ad0dcc,0x110101010021,[.raw 2 0x35dddfd 8 0x137022404013202]⟩,⟨2,0x15b30e84220af6e700c10a,0x1110010000112,[.raw 2 0x15f7fd7 12 0x13a020b0401390135013306]⟩,⟨2,0x52d523834ada63bf95ae4,0x1000120111100,[.raw 2 0x1fdf55f 12 0x12f012e012b020c08012c02]⟩,⟨2,0x13ee97d9c6934330ab4c08,0x110010000112,[.raw 2 0x35f7fd7 12 0x13002013501330132020608]⟩,⟨2,0x1d5ae023818de7cdfea552,0x110010001112,[.raw 2 0x35f7f57 12 0x13301320130060135020604]⟩,⟨2,0x392bc5972b8bae5c2837b8,0x1001020110001,[.raw 2 0x1f7f5fd 23 0x12d020a3a05390f330530052f0f2e0f2b0127021d0f13]⟩,⟨2,0x1617c26778ade20540fcf8,0x1001020111001,[.raw 2 0x1f7f57d 29 0x1330132012d060a3a053905380f330a3105300f2e052b0127021d0f15]⟩,⟨2,0x28e6328e3b64ec830c9e52,0x10120101100,[.raw 2 0x3ddf75f 8 0x12f02012e020b04]⟩,⟨2,0xa874b22a17704f1120b2a,0x121001010011,[.raw 2 0x377ddf5 8 0x13702012f020c04]⟩,⟨2,0xaf71d057ffd17afbf678e,0x121001011011,[.raw 2 0x377dd75 12 0x13701330132060138020c04]⟩,⟨2,0x44278b54e3aa17f59f0a6,0x1111001020011,[.raw 2 0x157dff5 12 0x137020c04012f012e012b06]⟩,⟨2,0x1c7ea3e9fbb0f3a0f2206a,0x1001011020011,[.raw 2 0x1f75ff5 8 0x12e02012b020a04]⟩,⟨2,0x7af2eb502ac35fd3347ea,0x110211000110,[.raw 2 0x35f5fd7 29 0xa3a053905380f330a3105300f2e052b0127021d0f1501350133013206]⟩,⟨2,0x1107fb4688b1fbc216ebb4,0x110100121100,[.raw 2 0x35df75f 8 0x12b020a04012e02]⟩,⟨2,0x4b235d06babe8879725db0,0x1010020000111,[.raw 2 0x1dfffd5 21 0x13a021939192f4b2e192c642b032802270a1d4b11]⟩,⟨2,0x12c85788db292236f1ac4e,0x1001200110001,[.raw 2 0x1f7f5fd 23 0x135020a3a05390f330530052f0f2e0f2b0127021d0f13]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6952.length) := [(0x53368367543abcc721ff2a,3,40),(0x2d9045fcb12dd9de7cce4,13,18),(0x42bd561316717c275cea74,13,48),(0x1231b8c3008bb2c5e78c68,15,58),(0x8bf0f4ba4cbdab598487e0,16,17),(0x77d316a74f4c30adf2f22e,16,43),(0x282ef4ffc979cb1dae8df6,16,52),(0xd5f23b310eba2471851194,16,58),(0xd75f0612c8248414f8f64,18,29),(0x52b2d1515c0f2616c7944c,18,32),(0x14489537adc0cb69df19b2,21,46),(0x32f8ea3188c354c536e68,22,39),(0xdede1f8d9f2191173e94ae,22,46),(0x1899b30cd0fece16a6bb4,23,25),(0x30d0c0c3ff42af4a25cd0,23,29),(0x2fdb09db4657df895dc0f4,24,25),(0xb4e9fc221769a0ede6e73c,24,35),(0x101873d62746b4321e7640,24,45),(0x96a0ce354fe86ad2c2da66,24,53),(0x24bd31f524ed6ea8f90560,25,29),(0x76e0e77c99acb4b6bd9846,25,46),(0xb98c201a81368d6d71c1a8,26,50),(0x12e2cba8bee8ef0e2fe108,26,58),(0x5a2704d22ade4f35d4d56,27,39),(0x3c4ec195e8613cf15cb48,27,58),(0x38778b7d1cb54c3db840c,28,29),(0x11c50c33a3b9dda30e87b9c,28,36),(0x30dc06c93e67d6b0a1b120,28,56),(0x51163e4e19c59ebde4c968,29,29),(0x9b0a99ff7dec788aeec8a,29,39),(0x6115506c13cdc7b61e5e,29,42),(0x270e27b293406cbe410524,30,57),(0x674f60dd6b43081825b110,30,58),(0x2d1781b7f5788074f0d094,31,32),(0x24c7eeb57e5e33d15d922,31,39),(0xf457b4a6f0b5c4480d38e6,31,58),(0x8fad5d9876c049b63162c,33,49),(0x2bb8e9b13630467284b98c,35,38),(0x204370c3265a22abbb0b3a,36,38),(0x1175ec7ccd95419642045c,36,42),(0x7344ad6e563052747f24e,38,49),(0x46cc7659dc6a52dcadab2,38,53),(0x353a5072a284629ad6523,38,58),(0xd8ee0c66caf41aa1277,39,39),(0xad984379dd5ef53cb77,39,42),(0xc97ac13ea83a1dd63be,39,48),(0x1ccf8de9d9205aaf10281,39,53),(0x4ed835edeb44bc0195190,39,56),(0x21633ac8ab33809fe9e860,39,57),(0x4a2c499dada1295965de5,40,45),(0xaa138dc8691c12a0d74ff,40,46),(0x2ad8bac37f48f9fc8dfbe,40,50),(0x13318137dfd38a557adb78,40,55),(0xb11f556cec4b4089ae40e,41,51),(0x1a7ab0d6c7eb91e42fb15b,41,53),(0x1b30871f58439b76dc290a,41,57),(0x14d142a8f5acbdf4ced166,41,58),(0x5bf3c9b568c8ee8ed2ed3,42,49),(0x938ee45c3a51057e7f3ec,42,50),(0x291137a55fa73c285403b84,47,47)]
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
theorem conclusion : AffineWireTree.Solves t6952 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6952

namespace W113Vega13.C00.N6953
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6953
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6953.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 22 → CachedRows.Data := ![⟨2,0x1be3f,0x1001010101120,[.raw 2 0x1f7775f 8 0x132020137022404]⟩,⟨2,4831,0x1001010100112,[.raw 2 0x1f777d7 12 0x13501320130020608013302]⟩,⟨2,27891,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,26852,0x1001210100110,[.raw 2 0x1f777d7 37 0x1af3801af3603903506a03203c23103c22e022a172706a024461d5a1b281408b319013302]⟩,⟨2,35522,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,42673,0x100100121100,[.raw 2 0x37df75f 8 0x12b02012e020a04]⟩,⟨2,14140,0x100100110200,[.raw 2 0x37df5ff 8 0x131020134020604]⟩,⟨2,0x1ae43,0x100100111200,[.raw 2 0x37df57f 8 0x12b020136020604]⟩,⟨2,37091,0x1001010101210,[.raw 2 0x1f77777 12 0x13202013601330131020608]⟩,⟨2,47122,0x1201010100110,[.raw 2 0x1f777d7 12 0x1320131012c020c08013302]⟩,⟨2,23696,0x120101011001,[.raw 2 0x37ddd7d 12 0x13302013801370132020c08]⟩,⟨2,53580,0x110101010201,[.raw 2 0x35dddfd 12 0x13601330131020608013202]⟩,⟨2,2830,0x20110101100,[.raw 2 0x3fd775f 8 0x12f020137020c04]⟩,⟨2,0x2090b,0x210010000111,[.raw 2 0x3df7fd5 8 0x13002013a020c04]⟩,⟨2,0x1b1e2,0x10120101100,[.raw 2 0x3ddf75f 8 0x12f02012e020b04]⟩,⟨2,6291,0x1001121111000,[.raw 2 0x1f5d57f 12 0x13a012f012e020c08013002]⟩,⟨2,76827,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,10983,0x1001101111002,[.raw 2 0x1f5d57f 12 0x13501330132020608013002]⟩,⟨2,1853,0x110010000112,[.raw 2 0x35f7fd7 12 0x13002013501330132020608]⟩,⟨2,10981,0x110010001112,[.raw 2 0x35f7f57 12 0x13301320130060135020604]⟩,⟨2,53080,0x1000110121100,[.raw 2 0x1fd775f 12 0x12f012e012b020c08013702]⟩,⟨2,54910,0x1011011020011,[.raw 2 0x1d75ff5 8 0x12e020a04012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6953.length) := [(1926,0,0),(6041,0,1),(5163,0,2),(5587,0,3),(3708,0,4),(5239,0,5),(6388,0,6),(5603,0,7),(6117,0,8),(6134,0,9),(5554,0,10),(5238,0,11),(5788,0,12),(2615,1,1),(5069,1,2),(5132,1,3),(5872,1,4),(5038,1,5),(5432,1,6),(5444,1,7),(4598,1,8),(4561,1,9),(4960,1,10),(5030,1,11),(5695,1,12),(2459,2,2),(5114,2,3),(5380,2,4),(4914,2,5),(4286,2,6),(5009,2,7),(5842,2,8),(5857,2,9),(5319,2,10),(5270,2,11),(4507,2,12),(0x15b174,2,36),(2572,3,3),(5597,3,4),(5128,3,5),(5089,3,6),(5135,3,7),(5102,3,8),(5103,3,9),(5135,3,10),(5124,3,11),(5139,3,12),(5391,3,23),(4787,3,38),(1798,4,4),(5626,4,5),(6608,4,6),(5320,4,7),(6061,4,8),(6063,4,9),(5535,4,10),(5294,4,11),(5638,4,12),(2336,5,5),(3579,5,6),(5249,5,7),(5844,5,8),(5843,5,9),(5351,5,10),(5330,5,11),(4472,5,12),(1575,6,6),(6446,6,7),(5251,6,8),(5202,6,9),(5083,6,10),(5172,6,11),(5562,6,12),(2495,7,7),(5094,7,8),(5060,7,9),(5024,7,10),(4830,7,11),(5573,7,12),(1859,8,8),(3749,8,9),(4945,8,10),(5410,8,11),(5461,8,12),(1851,9,9),(4976,9,10),(5416,9,11),(5407,9,12),(2570,10,10),(5227,10,11),(5066,10,12),(2584,11,11),(4750,11,12),(2842,12,12),(60474,12,22),(0x26d0a2,12,48),(0x8871d,12,50),(0x1fe30,12,52),(83934,13,50),(0x932c3,14,50),(0x46e17,16,46),(0x810be,17,36),(1076,17,39),(28825,18,32),(0x28d77,18,55),(0x1a116,18,56),(0x78e9a,22,50),(0x606d9,23,35),(0xe1d1a,24,35),(0x11c659,24,36),(0x9ca36,24,50),(0x2450f,25,47),(67699,26,50),(0x27c76,27,36),(94187,27,51),(65576,28,51),(0x2f35d,29,36),(1991,29,39),(0x5a41d,29,46),(0xcd3a7,31,35),(81627,31,51),(14124,31,56),(69958,32,50),(0x1dc7d,32,53),(0xd8cbf,33,36),(6542,33,39),(0x64875,34,46),(0x51f98,35,46),(0x5ed08,35,53),(0x671d1,35,56),(30147,36,38),(0x21fe23,36,47),(0x26f01,36,48),(0x132661,36,52),(0x29d54f,36,54),(0x473d9,36,57),(1062,39,39),(46851,39,53),(33127,39,54),(26038,39,57),(45760,40,52),(0xf8ba5,44,46),(0x15b82d,44,54),(0xb84b4,44,56),(0x74848,45,46),(0x4c6b0,45,52),(0xe953c,46,53),(0x284c0,47,47),(0x3b031,47,48),(0x39eb5,47,53),(0x4d635,47,56),(0x2a1d7,47,57),(9533,50,57),(0x9a35f,53,56),(0x2bae1,53,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(476,![10,-13,25,0,2,33,36,-13,-40,-40,-6,3,12]),(743,![17,-8,2,0,22,-9,-40,17,-19,-19,-2,9,5]),(129,![16,-7,-13,0,6,18,2,20,-2,-2,-2,-40,-36]),(0x28f5a,![1,-3,-3,0,3,4,-1,-4,2,2,-4,-1,4]),(605,![24,26,-25,0,11,-28,32,26,-5,-5,-8,-18,40])]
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
theorem conclusion : AffineWireTree.Solves t6953 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6953

namespace W113Vega13.C00.N6954
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6954
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6954.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,13506,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13602012b020604]⟩,⟨2,40494,0x1200100110100,[.raw 2 0x1fdf5df 12 0x131020c0401330132012c06]⟩,⟨2,6302,0x100100110200,[.raw 2 0x37df5ff 8 0x131020134020604]⟩,⟨2,81299,0x100100111200,[.raw 2 0x37df57f 8 0x12b020136020604]⟩,⟨2,920,0x2001010101110,[.raw 2 0x3f77757 8 0x132020139020604]⟩,⟨2,501,0x1001010201110,[.raw 2 0x1f77f57 31 0x132022d395f3801963305312830022a6e232220021d101c2419241301eb19]⟩,⟨2,19721,0x1001210100110,[.raw 2 0x1f777d7 37 0x1af3801af3603903506a03203c23103c22e022a172706a024461d5a1b281408b319013302]⟩,⟨2,75116,0x1201010100110,[.raw 2 0x1f777d7 29 0xf392d3223310a300a2e0f2c01270a2302190412040e020d2d19013302]⟩,⟨2,1000,0x1001010101210,[.raw 2 0x1f77777 12 0x13202013601330131020608]⟩,⟨2,0x2b374,0x1001010101120,[.raw 2 0x1f7775f 8 0x132020137022404]⟩,⟨2,0x24e7a,0x1011011000211,[.raw 2 0x1d75ff5 8 0x136020604012b02]⟩,⟨2,0x18da8,0x100100121100,[.raw 2 0x37df75f 8 0x12b02012e020a04]⟩,⟨2,0x18e07,0x10120101100,[.raw 2 0x3ddf75f 8 0x12f02012e020b04]⟩,⟨2,28430,0x1011011020011,[.raw 2 0x1d75ff5 8 0x12e020a04012b02]⟩,⟨2,31376,0x1001101111002,[.raw 2 0x1f5d57f 12 0x13501330132020608013002]⟩,⟨2,73538,0x110010000112,[.raw 2 0x35f7fd7 12 0x13002013501330132020608]⟩,⟨2,39469,0x110010001112,[.raw 2 0x35f7f57 12 0x13301320130060135020604]⟩,⟨2,56459,0x1000110121100,[.raw 2 0x1fd775f 12 0x12f012e012b020c08013702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6954.length) := [(2115,0,0),(5106,0,1),(4646,0,2),(4912,0,3),(5513,0,4),(4540,0,5),(4602,0,6),(5063,0,7),(5280,0,8),(5236,0,9),(4760,0,10),(5191,0,11),(4570,0,12),(2465,1,1),(5021,1,2),(4955,1,3),(4887,1,4),(5061,1,5),(4986,1,6),(4912,1,7),(4882,1,8),(4870,1,9),(4960,1,10),(4887,1,11),(5025,1,12),(2455,2,2),(4991,2,3),(5039,2,4),(4871,2,5),(4869,2,6),(5075,2,7),(5084,2,8),(5046,2,9),(4905,2,10),(5039,2,11),(4873,2,12),(0x2bf6f,2,57),(2507,3,3),(4883,3,4),(4968,3,5),(4995,3,6),(5020,3,7),(4944,3,8),(4972,3,9),(4981,3,10),(4993,3,11),(4982,3,12),(6964,3,40),(0x17789c,3,46),(2364,4,4),(5115,4,5),(5177,4,6),(4780,4,7),(4761,4,8),(4871,4,9),(5097,4,10),(4826,4,11),(5121,4,12),(2383,5,5),(4826,5,6),(5112,5,7),(5071,5,8),(5083,5,9),(4845,5,10),(5103,5,11),(4814,5,12),(2382,6,6),(5057,6,7),(5052,6,8),(5027,6,9),(4845,6,10),(5038,6,11),(4866,6,12),(0xcfaf1,6,25),(0x1caa2f,6,44),(2471,7,7),(4895,7,8),(4861,7,9),(4998,7,10),(4878,7,11),(5060,7,12),(0x5e487,7,47),(0xf1051,7,50),(2412,8,8),(4835,8,9),(5050,8,10),(4868,8,11),(5063,8,12),(2386,9,9),(5032,9,10),(4882,9,11),(5045,9,12),(0xa11b2,9,57),(2447,10,10),(5003,10,11),(4901,10,12),(0x2fb99,10,51),(2443,11,11),(5051,11,12),(2420,12,12),(0x1b9c63,12,48),(99210,13,51),(0x7d76d,14,50),(0x814d8,15,50),(0x9cd9d,17,36),(0x5f4ba,17,50),(20411,18,29),(0x201ed,19,56),(16120,20,46),(28759,22,46),(0x358af,23,47),(0x82a5a,23,50),(0x2178d,23,57),(0x14cb80,24,35),(0x128b93,24,36),(1654,24,57),(0x1b11a,25,46),(0x34a81,25,47),(0x1a108,25,51),(0x1e8c6,26,47),(0xc677d,26,50),(22100,26,57),(32105,27,56),(24394,28,56),(0x35a64,29,36),(3414,29,39),(0x5bc1a,29,46),(73285,29,56),(0x1ba79,31,47),(0x87298,32,36),(0x24937,32,44),(0x27aa9,32,48),(0x10c06b,33,36),(4850,33,39),(0x260b0,33,45),(1705,33,56),(0x1b3773,34,46),(0x622dc,34,56),(0x54a3f,35,52),(0x159c03,35,53),(13456,36,38),(1129,36,39),(0x4d91e8,36,54),(65907,39,53),(28062,40,46),(14800,42,50),(0x4d96c,43,56),(0x1b3a0a,43,57),(0x10419e,44,46),(0x2671af,44,54),(0xc20d1,45,57),(45153,46,46),(0x23a535,46,53),(0x5761c,46,57),(0xd3352,47,47),(42914,48,54),(23222,48,57),(16981,49,56),(0x94e9b,51,51),(0x8deb1,52,57),(0x7119c,53,56),(0x7f78d,53,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1199,![40,-8,13,0,-24,20,17,-10,-15,-14,10,-11,17]),(1780,![7,-18,-33,0,-11,27,-3,-15,25,40,-7,-14,-3])]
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
theorem conclusion : AffineWireTree.Solves t6954 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6954

namespace W113Vega13.C00.N6955
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6955
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6955.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0x2c736b93651e2bec,0x1001020101110,[.raw 2 0x1f7f757 17 0x13202023301310130012f022e0125020d]⟩,⟨2,0x112a2e2974f8b951e,0x1001010201110,[.raw 2 0x1f77f57 29 0x132020a350f3305310530052c0525142414230420021d021902151919]⟩,⟨2,0x2d03bd8a64774fbe2,0x1001010102110,[.raw 2 0x1f777d7 6 0x13202013302]⟩,⟨2,0x3634fcef059a1c1a8,0x100100121100,[.raw 2 0x37df75f 8 0x12b02012e020a04]⟩,⟨2,0x1633fda90a4b2ea8,0x100100110200,[.raw 2 0x37df5ff 8 0x131020134020604]⟩,⟨2,0x222166fc5716ea414,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x23a92e6f2e009f0a8,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x2001bc46f89d05d80,0x110101011002,[.raw 2 0x35ddd7f 12 0x13302013501320130020608]⟩,⟨2,0x1a3c313accd4d21de,0x1001210100110,[.raw 2 0x1f777d7 27 0x1963719367d327d31642e042a01273c1d0a19281401fa15013302]⟩,⟨2,0x53d31535348326196,0x1001010100112,[.raw 2 0x1f777d7 12 0x13501320130020608013302]⟩,⟨2,0x44538a15b89fdfaf6,0x1000210101100,[.raw 2 0x1ff775f 22 0x13702012a01290128012701261421461d141a01af11]⟩,⟨2,0x2d1c8ca15e82fbf2,0x1000120111100,[.raw 2 0x1fdf55f 8 0x137020404012c02]⟩,⟨2,0x32937875740d6f100,0x1000120101100,[.raw 2 0x1fdf75f 21 0x13702052f052e0a2c052b0220021d021a040d0f11]⟩,⟨2,0x2ee4fef0d715355f0,0x110121010001,[.raw 2 0x35dddfd 17 0x23301310130012f022e0125020d013202]⟩,⟨2,0x1a40e51b805eb52e,0x1000110201100,[.raw 2 0x1fd7f5f 25 0x13702322c012902842328203e1d141a141614130a0d01cd13]⟩,⟨2,0xf148d4a1fb94d4c4,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13602012b020604]⟩,⟨2,0x14468c8680951f59e,0x110010000112,[.raw 2 0x35f7fd7 12 0x13002013501330132020608]⟩,⟨2,0x27b8b6ad638a48134,0x110010001112,[.raw 2 0x35f7f57 12 0x13301320130060135020604]⟩,⟨2,0x12c6d5779fa6eebc0,0x111021000011,[.raw 2 0x357dff5 8 0x12c020137020404]⟩,⟨2,0x16c8ebef5abf9c996,0x1011011020011,[.raw 2 0x1d75ff5 8 0x12e020a04012b02]⟩,⟨2,0xf1d45a99769ab602,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6955.length) := [(0x103f8f4784cb9dc7d8,1,17),(0x23d69bab7117aed66,6,39),(0x2e2ac1fad710b2956,9,39),(0x44e4b31d8cfed7354,12,17),(0x11d5370e8be20fd3fa,12,43),(0x6b500a650498ab3ca,13,46),(0xa6845a3c1b97c5926,13,50),(0x6dde36f5f6318787a,13,51),(0x4fb75324b4b280670,14,48),(0x1384c4ee9a9bde3998,15,55),(0x984302a7cf9a06b0,16,17),(0x93988a6fa79b05172,16,46),(0xe813c0778ac9e1fb8,16,52),(0x6b3fda89b0ab8f410,16,54),(0x8c76632f53040fa68,17,35),(0x1c9362c9f0602571dc,17,36),(0x7e192c4f6421362,17,39),(0x4ca15bf7fa98bffac,19,32),(0x503613b93065a545e,19,46),(0x5fdcfc77f38f162cc,19,49),(0xb1ea65d25e28478b4,19,54),(0x4511849ef4009156e,20,44),(0xe086434dfb2d0d0e0,20,55),(0x118ca1a51409bde050,21,35),(0x730d0a1374a6860ca,21,55),(0xc41e1cad2479f5f6,22,51),(0x2b863f074e6a19de8,23,29),(0x22708a4c4d3fc46d0,24,25),(0xa51217c13d839bd0,24,29),(0x24565dba16a7d000c,24,35),(0xc2b501705712d88da,24,50),(0x1b240ade313f6395c,25,29),(0x68dc4567365736126,25,46),(0xcf4ea3612f1a1e58e,25,47),(0x47d50c1f3511edfba,25,53),(0x11a7977ca4e69f0c60,25,54),(0x14564d13ed1fd9312c,26,35),(0x69c6df4a2b6310e12,27,55),(0x1a4cca5e6a1294c8,28,53),(0x7d5daaca011ca92a0,29,29),(0xa76fb6dd01e7ae0,29,38),(0xc4cf0da1bf12252e,29,39),(0xe08d069721ce2afde,29,47),(0x25fb41362624a0dd8,30,55),(0x2733abdbf44f8ff94,31,32),(0xb5ed4316b84c625dc,31,46),(0x6d75d596d76328bb0,31,54),(0x28e9bddae9ca757cb8,32,36),(0x14736ab30cfb939a,32,39),(0xa0d58bc12d3028322,32,48),(0xa06767875f97724c,33,33),(0x58ebbfcfb87066c68,33,35),(0xfae9cc0befbb13020,33,48),(0x25ff9030de90a3d18,33,51),(0x56e14ee6cac5ab498,33,55),(0x4eb6f8f8af0b24fd0,35,38),(0x30853f0c6be1e6ef2,35,42),(0x10b29a177a4ab65bd,38,51),(0x9d1a19f72a8428,39,46),(0xe2436214fac66e3c,39,49),(0x1957dcccb7c467327,39,54),(0x21910c64720548fdd,40,51),(0x120e512a33915c387,41,46),(0x618e5060b315cd38,42,49),(0xda155da728b6456e,42,55),(0x17757b740ee7645ce,44,53),(0x393ae58d12ad2eecc,44,54),(0x105e834393b45abb4e,45,53),(0x17f1a5ffcddb09b5d9,47,47),(0x1939c874a621c352e7,48,54),(0x6ad6ac951b29858be,49,49)]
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
theorem conclusion : AffineWireTree.Solves t6955 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6955

namespace W113Vega13.C00.N6956
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6956
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6956.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0x4e5e6068c196d90,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x72e95d2edc12d4,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x2b83bbd3a739d62,0x110101011002,[.raw 2 0x35ddd7f 12 0x13302013501320130020608]⟩,⟨2,0x347444d0ac04622,0x110101012001,[.raw 2 0x35dddfd 6 0x13302013202]⟩,⟨2,0x13a222cb63c235a,0x1011010201110,[.raw 2 0x1d77f57 14 0x132020a04013601350130020608]⟩,⟨2,0x9d77b2ea33cd292,0x1001010102110,[.raw 2 0x1f777d7 6 0x13202013302]⟩,⟨2,0x20dca60d7c077f2,0x1000120111100,[.raw 2 0x1fdf55f 12 0x12f012e012b020c08012c02]⟩,⟨2,0x5058b73aaa39cec,0x100100121100,[.raw 2 0x37df75f 8 0x12b02012e020a04]⟩,⟨2,0x3ef5bb54bbe65a,0x100100110200,[.raw 2 0x37df5ff 8 0x131020134020604]⟩,⟨2,0x3289f7ab3b49ac0,0x10120101100,[.raw 2 0x3ddf75f 8 0x12f02012e020b04]⟩,⟨2,0x164e882aef9844,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,0xf8cfb394b0e10a,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x11813125cf39a62,0x1001121111000,[.raw 2 0x1f5d57f 24 0x7d3619351934192f7d2e012704261e171e1401c813013002]⟩,⟨2,0x50558d93b36cd0,0x1101021010011,[.raw 2 0x177ddf5 8 0x12e020b04012f02]⟩,⟨2,0x6644964e71528be,0x210010000111,[.raw 2 0x3df7fd5 10 0x130020136020c020906]⟩,⟨2,0x1a6e6317ae6625a,0x110020000111,[.raw 2 0x35fffd5 24 0x130027d3619351934192f7d2e012704261e171e1401c813]⟩,⟨2,0x35a686d9267ab0,0x1201101111000,[.raw 2 0x1f5d57f 10 0x136020c020906013002]⟩,⟨2,0xc45a1ec3aae6e4,0x1101001210011,[.raw 2 0x177ddf5 25 0xf360a350a320530052e14230221041d040e140c0f15012f02]⟩,⟨2,0x1f6b959c2c7c5a0,0x1011011020011,[.raw 2 0x1d75ff5 8 0x12e020a04012b02]⟩,⟨2,0x19c7babb992d866,0x100101211000,[.raw 2 0x37ddd7f 28 0x13602373537313730012a0a1d0a1a3616361516140a0f160d028e17]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6956.length) := [(0x20bf2231a72dfc64,1,24),(0x1bd239d778aa5402,1,53),(0x17b5b7dc39059ea8,4,53),(0x6fceb6a6afaf15e,10,53),(0xdadc8874345fa30,12,18),(0x63d31024f02ee94,12,24),(0xd3a6a2f83ed63b8,12,31),(0x3727c3ec15da1ec4,12,43),(0xb8ef68ed071300a,13,50),(0xf4316591bef556a,13,52),(0x73ff3b72e9b84c8,14,32),(0x43aec2e07ff464,14,48),(0x55c2ef581f4aef0,15,36),(0x158383e6ed5cdb86,16,46),(0x1a7495980fed88a4,16,52),(0x170dd1f4a7c890dc,17,35),(0x3a518cfb96c8ac8,17,36),(0x1179260fdd031cc,18,36),(0xde36480f5bae052,20,50),(0x43009f32bb1786,20,52),(0x62dca622cb16a16,21,47),(0x1dbcc686dc35aee,22,46),(0x181882669429218,22,47),(0xa1b37e9934f79f8,23,35),(0xb4d3d3d6784794,23,36),(0x266a73ef3759c24,24,35),(0xca3bfe028151d00,24,50),(0x12e99ca73c02d2f4,25,46),(0xa88dda1ec123c30,25,47),(0x35c03f63f2dfb3e,25,52),(0x6be07c037c58604,25,53),(0x15a3edc0dde51b4,29,39),(0x15bcf7717b777930,29,46),(0x62719e5d3b7f28c,29,47),(0x7a82d0dc9b2e87e,29,50),(0x40b1020e0b4b260,31,32),(0x2f427beed0b8518,31,35),(0x6c5df691a1bda44,31,36),(0xfcc318ed400d0b4,32,36),(0x5c9435b21fd7d32,32,50),(0x959505f94b5d17c,32,53),(0x1b3152e563bb8aa4,32,54),(0x30c3c1e103cb033c,33,36),(0x1cfd478a20487a,33,39),(0x27e735bc892229c,33,54),(0x22ee8b923e800c6,34,53),(0x4ca11a7ef0b1b42,36,38),(0x3b3b8126efe1bc,36,42),(0x51854324eb06ca,36,49),(0xfde20e32cf1018,39,49),(0xab809b3499dc3d,39,52),(0x3982be62843a0,40,46),(0x87547a5f4a16a7,40,47),(0x2fe2bd80f150d2,41,47),(0x2179b3562f779227,44,46),(0x38e3b026e704f62,45,45),(0xfe483ae8536b09a,45,46),(0x79468de0ae514dc,45,48),(0x4a825cce37b14309,45,51),(0x214638084507854,46,50),(0xd8b1850fdd32292,46,54),(0x3121970773711a4c,47,47),(0x1336e43699356e72,47,53),(0x28535151eea6b82a,48,48),(0x809c9d56df3471,48,49),(0x29b3fe72ad8224a3,49,50),(0x12a0b1d0b819d884,49,53),(0x458c0f0563824053,49,54),(0x14c15b2f273152d6,50,52),(0x3e0dd6ec4761a007,51,51),(0x4102201290318467,52,54),(0x126937a54d4a3571,53,53)]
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
theorem conclusion : AffineWireTree.Solves t6956 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6956

namespace W113Vega13.C00.N6958
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6958
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6958.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x5deaebb1c00179aade5f234,0x1001010102110,[.raw 2 0x1f777d7 6 0x13202013302]⟩,⟨2,0x2a66a8b39316e5e2602bcc4,0x110101021001,[.raw 2 0x35ddf7d 12 0x1330201320131012e020a08]⟩,⟨2,0x457da858795bca83025866a,0x110101012001,[.raw 2 0x35dddfd 6 0x13302013202]⟩,⟨2,0x40acd51712f17e59c845614,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0xc0bcf1b6b2a7c610a1b2cc,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0xc0d8fe8a4ffdd491a234c8,0x1001010120110,[.raw 2 0x1f777d7 12 0x1320131012e020a08013302]⟩,⟨2,0x817bd3949c9d9baeb2f2ec,0x100101210001,[.raw 2 0x37dddfd 10 0x1340200040132020a04]⟩,⟨2,0x18aa73a9581b5fe192d2a3e,0x210010000111,[.raw 2 0x3df7fd5 12 0x130020134020c0209020308]⟩,⟨2,0x10797faedf6bbea3a8130c,0x1210010000111,[.raw 2 0x1df7fd5 12 0x130020c0401340209020306]⟩,⟨2,0x2504272a753fcd704c5bdc0,0x120111100,[.raw 2 0x3fdf55f 12 0x12f012e012b06012c020c04]⟩,⟨2,0x712c39281b7c063f8db398,0x1000120111100,[.raw 2 0x1fdf55f 12 0x12f012e012b020c08012c02]⟩,⟨2,0x71e231e89793ab12e5bbae,0x201101111000,[.raw 2 0x3f5d57f 12 0x13402090203060130020c04]⟩,⟨2,0x44bf4b35e72c3de4a0cd80,0x1001121111000,[.raw 2 0x1f5d57f 16 0x134012f012e020c020902030c013002]⟩,⟨2,0x3ee1e6c7dcec7802901fc6,0x1201101111000,[.raw 2 0x1f5d57f 12 0x134020c0209020308013002]⟩,⟨2,0xcd20d14dfa8fda989a66ba,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x25bf1b51e9d7fb5c1c63d30,0x101021010011,[.raw 2 0x377ddf5 12 0x12e012c012b06012f020c04]⟩,⟨2,0x1c064b62cb7b5fb78d7358e,0x100101211000,[.raw 2 0x37ddd7f 30 0x13402030437313730372d012a201d0a1a3616361516140a0f6e0c028e17]⟩,⟨2,0x5a0917d11d787b598a5764,0x1011010200111,[.raw 2 0x1d77fd5 30 0x37313730372d012a201d0a1a3616361516140a0f6e0c028e170134020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6958.length) := [(0x1071e9f220791ad671236e32,2,52),(0x105b1467180a2040b83dc0e4,6,29),(0x31fc0e66145e0e033647f8ea,10,47),(0x314b5c0a315836ecdd7e4740,10,53),(0xf93e8fb4af7a04a33bc5740,12,13),(0x55b9319efed9fe05ff7bc8,12,16),(0x55f68693ead7705b46471e0,12,17),(0x10a4e80f860743bdba6b6318,12,22),(0x2742d465f9e546fc2de51804,12,33),(0x10fdbb58c3a8921d132a20,12,38),(0xe1198e510fa5b95282076c,12,39),(0x4f6f5843b688e966954604e,13,46),(0xff7f453b4ae3adc0d6dce60,13,50),(0xc3590102b38d34acb79a070,13,53),(0x47cf27189cd95f043a1bea8,14,35),(0x118554c10f8fa556cb5998f0,14,36),(0x44a991324f26bb3154d9842,14,48),(0x6b0ec2ce47a0567b56015d4,14,52),(0x52504b07e23b008ec8558ce,17,51),(0x1d8c49cd18ce60211209438,18,32),(0x19c6e608391453b7ab61210,21,45),(0x9dcd9a35375c30b569cdd8,22,22),(0x669696ce019da2c5cace01c,22,24),(0x5192f2ca5d0b331deb35768,22,32),(0x3db80530c3ebc6046800ea2,22,47),(0x1fe229087291b6ee79abee0,22,50),(0x2919e26ca4fdd4ed921caab4,24,36),(0xaf64f58127da934b61dfc,24,39),(0x279d468cde19430d259bae10,24,50),(0x205518c083ff8a4a81703adc,24,52),(0xe330bf13c6101642203d5fa,25,49),(0x12729e87abb7e1962f023ae,26,50),(0x6a7e8d20872ee33d113f114,29,36),(0x7d1649f7da61359a4112a44,29,46),(0x9431a7dc75c43b85774182c,29,47),(0xfb66a95abdc98022b4a222,29,49),(0x1c2006e0e0cb2ff33b95b216,29,50),(0x3659693bd39185ff62fdd6e,29,52),(0x45fde547c022cb405d2b3ce,29,53),(0x4236b4b4faa36a63b0f7536,31,46),(0x6b21823a4b99cc134b49be8,31,48),(0x316806b993e303efba141dc8,32,36),(0x3af7ea49c2ffa01d6bc82e2,32,44),(0x456d26033fc006ba44d1fa2,32,48),(0xd99f3ed7318154e1a86ad3a,32,52),(0x15093e67802f65acbf0f4c28,32,53),(0x66f14519fec10797c6b29a8,33,48),(0x4aaa836e5978b786f34094e,33,50),(0x107960d85ee9482842ab1130,33,52),(0x468240d34f6b525fc537de8,35,45),(0x38b972167a47343228fcf2e,35,48),(0x4b2664b0176a56db24ffad8,35,53),(0x716b139f6ba44a73e032,39,46),(0x6a5fdcea15a28c35e160e4,39,48),(0x85701a0836120140b4e183,41,46),(0x9f4967be0ca1e5b638826a,42,46),(0x4a2ed0400a91cc5cf4df5d7,44,46),(0x4e92d98038ed6203318f12c,44,49),(0xe026f2b97d8cf26bd96bce7,45,45),(0x351f0db0aacff502552ed47d,45,51),(0xc5febb5480cedf9fae39b46,46,46),(0x170ac4a6e74acefccbcf971,46,52),(0x16af64823f143c925440b37f,46,53),(0xb57b808065270c25028c1d,48,50),(0x1d7431bac8cdabf43ee84c69,49,50),(0x1469bdf7146fa5a89150e727,49,51),(0x796c1767a25a0a9ae6cb4d9,49,53),(0x283a6fddd985146267fbcb46,50,50),(0xefada4e938c2a6d27a710dc,51,51)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x88fb5a5ddade89d50d444,![14,17,16,40,-9,-33,-15,30,7,-13,18,-24,0]),(0x1edf76f75f1cbdf73b11da4,![3,-3,2,1,0,2,3,1,-4,-4,1,-1,0]),(0x65883fe5d1f5f4b4c2b1c,![15,3,-9,17,24,2,-38,3,-3,-24,-40,16,0]),(0x1a9982bf934e57c4e3938,![26,-15,-2,-39,10,29,-37,-12,16,5,13,-40,0])]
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
theorem conclusion : AffineWireTree.Solves t6958 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6958

namespace W113Vega13.C00.N6960
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6960
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6960.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x12aba664c1fce40,0x1001010101120,[.raw 2 0x1f7775f 25 0x132020a3505340f330530052e0a240221061d02130a011e15]⟩,⟨2,0x61c0e12d5c0d80,0x1001010102110,[.raw 2 0x1f777d7 6 0x13202013302]⟩,⟨2,0xbb8eeca8011da4,0x110101021001,[.raw 2 0x35ddf7d 27 0x1330214351e321431142e052d0620081d041a0618020e040d2d17]⟩,⟨2,0x53c2678d7a80cc,0x110101012001,[.raw 2 0x35dddfd 6 0x13302013202]⟩,⟨2,0x1c6b9aea65045c,0x110101010021,[.raw 2 0x35dddfd 25 0xa3505340f330530052e0a240221061d02130a011e15013202]⟩,⟨2,0x83845c84f4e650,0x210010000111,[.raw 2 0x3df7fd5 14 0x13002013401330132020c02090a]⟩,⟨2,0x65bf708e1ef27c,0x1210010000111,[.raw 2 0x1df7fd5 14 0x130020c04013401330132020908]⟩,⟨2,0x7a304966a61b8,0x110020000111,[.raw 2 0x35fffd5 18 0x13002013401330132012f012e020c02090e]⟩,⟨2,0x31d6693de6244,0x1001010120110,[.raw 2 0x1f777d7 27 0x14351e321431142e052d0620081d041a0618020e040d2d17013302]⟩,⟨2,0xf1aac7104e5dc4,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x6e5bdcf8ba8f10,0x110101001112,[.raw 2 0x35ddf57 6 0x13602012d02]⟩,⟨2,0x144e4e3edab7fc,0x101101210001,[.raw 2 0x375ddfd 16 0x1360134012d02090801350133013206]⟩,⟨2,0x84febf944d2f0,0x1011010201111,[.raw 2 0x1d77f55 22 0x12a01290128012701261421141a461601af11013402]⟩,⟨2,0x4411c1052d5bac,0x100101210000,[.raw 2 0x37dddff 22 0x13402012a01290128012701261421141a461601af11]⟩,⟨2,0xba28a6bc9ae5c,0x100101211000,[.raw 2 0x37ddd7f 34 0x13401330132066e3537316e2d062a16213c1d101a16187e162615100f160e03d119]⟩,⟨2,0x184430ee8400e4,0x1001010110002,[.raw 2 0x1f775ff 6 0x12d02013602]⟩,⟨2,0x87245398d2d7f0,0x1000120111100,[.raw 2 0x1fdf55f 12 0x12f012e012b020c08012c02]⟩,⟨2,0x626a5904e24868,0x111021000011,[.raw 2 0x357dff5 12 0x12c02012f012e012b020c08]⟩,⟨2,0x2a1cd32521dc44,0x110101210000,[.raw 2 0x35dddff 12 0x134020a0401360132012d06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6960.length) := [(0x5560fc609073ac,2,39),(0x11422d3f09db3ee0,2,52),(0xb8fafb4b34385c,3,48),(0xe51c5e58cbe3e98,12,12),(0x3a58157f880e3a8,12,13),(0x41c7ce177115648,12,26),(0x5596277e3bcf2e8,12,33),(0x4b3c0d755e964c,13,48),(0x160a7fc75279270,13,54),(0x4ec8bf9395a9e0,14,31),(0x475f2d61a6b0910,14,36),(0xfde70a6810610,14,39),(0xf465cd210948ec,14,44),(0x22dacdb4954140,14,51),(0x35146d44ff7454,16,48),(0x182b1e668eddbd8,18,32),(0x4bad206eb44d4,22,38),(0x1cf76c20acad35c,22,47),(0x14d07d23ceb2ddc,22,50),(0x6f9c626f71ba8,23,29),(0x222a5be7fd3ba0,23,53),(0x49de0ab11e5c20,24,25),(0x19d878217dde678,24,29),(0xe0c5230ef494ad0,24,36),(0x5af17d278b02c,24,39),(0x164249c65f08a08,24,44),(0x7675e6b1617a090,24,50),(0x5c6f9ccacd7bac4,24,51),(0x367b84a44a5918,24,52),(0x24b2a3b291a66d0,24,53),(0x5a2163ca4a2208,26,48),(0x17f9cf4be25aca8,26,50),(0x2550ccd5bd780c,26,53),(0xbe7e4dbdfcf30,27,29),(0x38c8eea1bebfc8,29,29),(0x3b2150363c91b8,29,36),(0xed209af7020d8,29,39),(0x19ec97ad1a3b35c,29,46),(0x2294f802e735f4,29,47),(0x2cdce86405c9440,29,52),(0x1813ae0bfa48e9c,29,54),(0x5c2d7fb7622008,31,46),(0x113b67a0764cb74,31,48),(0xc4e4bd34faa884,31,51),(0x2e86bdb32f08750,31,53),(0x5804866b31e74d0,32,36),(0x1eb3aa647811a4,32,45),(0x282ce3561e96440,32,47),(0x4fc9f757e61a00,32,50),(0x87837c5e4ae508,32,52),(0x20455cadcee6170,33,36),(0x21296f2e1a4d38,33,46),(0x13ee755966fc800,33,48),(0x1a92bae1c351e2,33,51),(0x128084765262cc,33,52),(0x418b23f9826a7b8,35,45),(0x23c32b81cd698,38,50),(0x53019ef0d26b1,40,51),(0x1143c8648f13ea,41,46),(0x2a13d2c8338182e,43,43),(0x83a2007086bf5d2,43,50),(0x574a16a3df1c102,45,45),(0x23a97768a6f2596,46,46),(0x29c03370518b4a0,46,48),(0x28b4b9de525191a,46,49),(0x148f8b1a67f1cf6,46,52),(0x79b454f60598ca,46,53),(0x263cda0849b2a0,48,48),(0x5b69559ef09837e,48,51),(0x1ddde8adc98e2aa,49,53),(0x460c1549742479b,51,51),(0x1e82578c505e072,53,54)]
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
theorem conclusion : AffineWireTree.Solves t6960 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6960

namespace W113Vega13.C00.N6961
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6961
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6961.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 29 → CachedRows.Data := ![⟨2,0x95dd40745c6873a,0x1001010101120,[.raw 2 0x1f7775f 25 0x132020a3505340f330530052e0a240221061d02130a011e15]⟩,⟨2,0x3c8ec8a77d257be,0x1001010102110,[.raw 2 0x1f777d7 6 0x13202013302]⟩,⟨2,0x5126cd4b5e135a,0x1001010120110,[.raw 2 0x1f777d7 29 0xa363c3541323c313c2e022602210220181d161a0218020e7d19013302]⟩,⟨2,0x599d074ecadd928,0x120101011001,[.raw 2 0x37ddd7d 21 0x1330205360a350532052f041d02160211020e0f11]⟩,⟨2,0x21153af23111c84,0x110101021001,[.raw 2 0x35ddf7d 29 0x133020a363c3541323c313c2e022602210220181d161a0218020e7d19]⟩,⟨2,0xde6486abfe7ca66,0x110101010021,[.raw 2 0x35dddfd 25 0xa3505340f330530052e0a240221061d02130a011e15013202]⟩,⟨2,0x96be34239c0c14,0x210010001111,[.raw 2 0x3df7f55 31 0x133013201300664366434022a02270126281d0a131412281101c80c029315]⟩,⟨2,0xa06ef1fc8868720,0x1210010000111,[.raw 2 0x1df7fd5 14 0x130020c04013401330132020908]⟩,⟨2,0x6f03513f8f12818,0x1011010200111,[.raw 2 0x1d77fd5 34 0x6e3537316e2d062a16213c1d101a16187e162615100f160e03d11901340133013206]⟩,⟨2,0x114b174e83faee8,0x1011010201111,[.raw 2 0x1d77f55 22 0x12a01290128012701261421141a461601af11013402]⟩,⟨2,0x43504a4bc0993fe,0x211010001111,[.raw 2 0x3d77f55 14 0x133013201300209080134020c04]⟩,⟨2,0x33b4d11acb1d60e,0x1001010121100,[.raw 2 0x1f7775f 31 0x136013301320202080a3505340f330530052e0a240221061d02130a011e15]⟩,⟨2,0x573e04650ce136a,0x210010000111,[.raw 2 0x3df7fd5 25 0x13002193605340a330a3201270821021d0a1202110a0c2315]⟩,⟨2,0x3169a8558d9bcc8,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x42b2be4c489f6d6,0x110101020011,[.raw 2 0x35ddff5 31 0xa3505340f330530052e0a240221061d02130a011e15013601330132020208]⟩,⟨2,0x2a3d1723970bce6,0x110101020111,[.raw 2 0x35ddfd5 41 0x2de3501963303a93102de2e01c82d162a082604c421018c1d1e181e151e0e0aad1901360133013206]⟩,⟨2,0xdd24f51cd5eb1ec,0x110121000111,[.raw 2 0x35ddfd5 41 0x7d3401963103903002932f04a62e212a06290b2601fa2401dc2102981f321b0bdc1901360133013206]⟩,⟨2,0x386ed35bb96d3d8,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x9448ced60709d3e,0x1001010120100,[.raw 2 0x1f777df 10 0x1360202040133020104]⟩,⟨2,0x7f456a3379afcdc,0x1001020111000,[.raw 2 0x1f7f57f 41 0x13601330132067d3401963103903002932f04a62e212a06290b2601fa2401dc2102981f321b0bdc19]⟩,⟨2,0xd121f7715afeb72,0x1001010121000,[.raw 2 0x1f7777f 41 0x136013301320602de3501963303a93102de2e01c82d162a082604c421018c1d1e181e151e0e0aad19]⟩,⟨2,0x5a26142cd506740,0x100101210000,[.raw 2 0x37dddff 22 0x13402012a01290128012701261421141a461601af11]⟩,⟨2,0x8cafc9ff7107926,0x100101211000,[.raw 2 0x37ddd7f 34 0x13401330132066e3537316e2d062a16213c1d101a16187e162615100f160e03d119]⟩,⟨2,0x9d4813fcce24a6e,0x1010010201110,[.raw 2 0x1df7f57 14 0x135013301320601340209020006]⟩,⟨2,0xa1981927da665c,0x1001010120000,[.raw 2 0x1f777ff 20 0x13602012a01290128012701265a21141a01af0f]⟩,⟨2,0xc80ff78232d4a4a,0x1001120111000,[.raw 2 0x1f5f57f 25 0xf360a330a320a24021f021d0218021402120f130130020604]⟩,⟨2,0x6b39903797173ce,0x1201101110000,[.raw 2 0x1f5d5ff 31 0x64366434022a02270126281d0a131412281101c80c02931501330132013006]⟩,⟨2,0x4704a089c05efa,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,0xaa670e653a6f884,0x110101210000,[.raw 2 0x35dddff 30 0x32360196350196344b33012a032801273220321d0a1c02ac150132020004]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6961.length) := [(0x80cf7d012d7cb36,0,40),(0x7f5a9ba5ebd482c4,0,54),(0x107ba99e4e680e44,2,39),(0x64bda79bc706e118,12,19),(0x2e92eca5d4cd11e4,12,26),(0x16237c1d3187e6100,12,33),(0xaa7dc0c46be6dd4,12,39),(0x3b30721de6ac3d0,14,14),(0x184bd583db0bc50,14,18),(0x3b35af52fa3b472,14,39),(0x1a6c73a9a2a46b40,14,46),(0x1a6c73a9a2a46b40,14,48),(0x268361544180a9d0,14,54),(0x50d9bdf3d7fdb8,17,17),(0x6633b72f5ac2434,17,18),(0x88820653d10d434,17,29),(0x181303edd0caeb48,17,36),(0xcd4c9aa6b6f4d2,17,39),(0xfcdda8ab0b15966,17,49),(0x5018923c6b4c5462,17,52),(0x272d754ea36cdc4,18,22),(0x625c60a040a28e0,18,32),(0x54c8ecd06f0ff402,18,54),(0x1040dc44f2c5a4,20,20),(0x1d4689c9cb93515c,20,36),(0x144792b2b37762ec,21,29),(0x1f9bb5156162b2cc,21,36),(0x6cfeb5c347190c,22,22),(0x36098707b06b4a76,22,45),(0x972591a30b82f4e,22,48),(0x65b81707ff92a18,22,49),(0x19099bc06ef1adc8,22,50),(0x2723b4e5bd3ee28c,22,53),(0x502c55b75c8e654,24,26),(0x17e6ef4d544f3b4,24,33),(0x703e8cfaf8d3d7c,24,43),(0x8c9f1bb01241bea,24,48),(0x1866572174bf47c4,24,53),(0x6711db3d52e619ee,24,54),(0xe444c7f5bd9f2f0,26,50),(0x20c7f51a229d9558,27,52),(0xe7688c1f1ad98bc,27,54),(0x2413cb3593ce9be0,29,29),(0x181f24dbea5d7b2,29,39),(0x27099c065a88f072,29,47),(0x1c73c61d581ac176,29,52),(0xfcdda8ab0b15966,31,48),(0x1cc3683aebf8b42a,31,51),(0x910a83188035af4,32,47),(0x39587675e074aa96,33,43),(0x647dde3399e9588,33,47),(0x92852d390e7261e,33,49),(0xde6e7aa0425b4fa,33,51),(0xaf38044c9e40e58,36,38),(0x11161ddaa5f1759,38,51),(0x8c5494bc4057a68,39,47),(0x2ecbe2cad60c3bf,40,51),(0x341986588874997e,47,47)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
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
theorem conclusion : AffineWireTree.Solves t6961 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6961

namespace W113Vega13.C00
open QuadraticCertificate FlatCases
theorem solve6961 : AffineWireTree.Solves t6961 goal := N6961.conclusion
theorem solve6960 : AffineWireTree.Solves t6960 goal := N6960.conclusion
theorem solve6959 : AffineWireTree.Solves t6959 goal := AffineWireTree.combine t6959 l6959 goal solve6960 solve6961
theorem solve6958 : AffineWireTree.Solves t6958 goal := N6958.conclusion
theorem solve6957 : AffineWireTree.Solves t6957 goal := AffineWireTree.combine t6957 l6957 goal solve6958 solve6959
theorem solve6956 : AffineWireTree.Solves t6956 goal := N6956.conclusion
theorem solve6955 : AffineWireTree.Solves t6955 goal := N6955.conclusion
theorem solve6954 : AffineWireTree.Solves t6954 goal := N6954.conclusion
theorem solve6953 : AffineWireTree.Solves t6953 goal := N6953.conclusion
theorem solve6952 : AffineWireTree.Solves t6952 goal := N6952.conclusion
theorem solve6951 : AffineWireTree.Solves t6951 goal := AffineWireTree.combine t6951 l6951 goal solve6952 solve6953
theorem solve6950 : AffineWireTree.Solves t6950 goal := AffineWireTree.combine t6950 l6950 goal solve6951 solve6954
theorem solve6949 : AffineWireTree.Solves t6949 goal := N6949.conclusion
theorem solve6948 : AffineWireTree.Solves t6948 goal := N6948.conclusion
theorem solve6947 : AffineWireTree.Solves t6947 goal := AffineWireTree.combine t6947 l6947 goal solve6948 solve6949
theorem solve6946 : AffineWireTree.Solves t6946 goal := AffineWireTree.combine t6946 l6946 goal solve6947 solve6950
theorem solve6945 : AffineWireTree.Solves t6945 goal := AffineWireTree.combine t6945 l6945 goal solve6946 solve6955
theorem solve6944 : AffineWireTree.Solves t6944 goal := AffineWireTree.combine t6944 l6944 goal solve6945 solve6956
theorem solve6943 : AffineWireTree.Solves t6943 goal := N6943.conclusion
theorem solve6942 : AffineWireTree.Solves t6942 goal := N6942.conclusion
theorem solve6941 : AffineWireTree.Solves t6941 goal := N6941.conclusion
theorem solve6940 : AffineWireTree.Solves t6940 goal := AffineWireTree.combine t6940 l6940 goal solve6941 solve6942
theorem solve6939 : AffineWireTree.Solves t6939 goal := AffineWireTree.combine t6939 l6939 goal solve6940 solve6943
theorem solve6938 : AffineWireTree.Solves t6938 goal := N6938.conclusion
theorem solve6937 : AffineWireTree.Solves t6937 goal := N6937.conclusion
theorem solve6936 : AffineWireTree.Solves t6936 goal := N6936.conclusion
theorem solve6935 : AffineWireTree.Solves t6935 goal := AffineWireTree.combine t6935 l6935 goal solve6936 solve6937
theorem solve6934 : AffineWireTree.Solves t6934 goal := AffineWireTree.combine t6934 l6934 goal solve6935 solve6938
theorem solve6933 : AffineWireTree.Solves t6933 goal := AffineWireTree.combine t6933 l6933 goal solve6934 solve6939
theorem solve6932 : AffineWireTree.Solves t6932 goal := AffineWireTree.combine t6932 l6932 goal solve6933 solve6944
theorem solve6931 : AffineWireTree.Solves t6931 goal := AffineWireTree.combine t6931 l6931 goal solve6932 solve6957
theorem solve6930 : AffineWireTree.Solves t6930 goal := N6930.conclusion
theorem solve6929 : AffineWireTree.Solves t6929 goal := N6929.conclusion
theorem solve6928 : AffineWireTree.Solves t6928 goal := N6928.conclusion
theorem solve6927 : AffineWireTree.Solves t6927 goal := AffineWireTree.combine t6927 l6927 goal solve6928 solve6929
theorem solve6926 : AffineWireTree.Solves t6926 goal := N6926.conclusion
theorem solve6925 : AffineWireTree.Solves t6925 goal := N6925.conclusion
theorem solve6924 : AffineWireTree.Solves t6924 goal := AffineWireTree.combine t6924 l6924 goal solve6925 solve6926
theorem solve6923 : AffineWireTree.Solves t6923 goal := AffineWireTree.combine t6923 l6923 goal solve6924 solve6927
theorem solve6922 : AffineWireTree.Solves t6922 goal := AffineWireTree.combine t6922 l6922 goal solve6923 solve6930
theorem solve6921 : AffineWireTree.Solves t6921 goal := N6921.conclusion
theorem solve6920 : AffineWireTree.Solves t6920 goal := N6920.conclusion
theorem solve6919 : AffineWireTree.Solves t6919 goal := AffineWireTree.combine t6919 l6919 goal solve6920 solve6921
theorem solve6918 : AffineWireTree.Solves t6918 goal := N6918.conclusion
theorem solve6917 : AffineWireTree.Solves t6917 goal := AffineWireTree.combine t6917 l6917 goal solve6918 solve6919
theorem solve6916 : AffineWireTree.Solves t6916 goal := N6916.conclusion
theorem solve6915 : AffineWireTree.Solves t6915 goal := N6915.conclusion
theorem solve6914 : AffineWireTree.Solves t6914 goal := N6914.conclusion
theorem solve6913 : AffineWireTree.Solves t6913 goal := N6913.conclusion
theorem solve6912 : AffineWireTree.Solves t6912 goal := N6912.conclusion
theorem solve6911 : AffineWireTree.Solves t6911 goal := AffineWireTree.combine t6911 l6911 goal solve6912 solve6913
theorem solve6910 : AffineWireTree.Solves t6910 goal := AffineWireTree.combine t6910 l6910 goal solve6911 solve6914
theorem solve6909 : AffineWireTree.Solves t6909 goal := AffineWireTree.combine t6909 l6909 goal solve6910 solve6915
theorem solve6908 : AffineWireTree.Solves t6908 goal := AffineWireTree.combine t6908 l6908 goal solve6909 solve6916
theorem solve6907 : AffineWireTree.Solves t6907 goal := AffineWireTree.combine t6907 l6907 goal solve6908 solve6917
theorem solve6906 : AffineWireTree.Solves t6906 goal := N6906.conclusion
theorem solve6905 : AffineWireTree.Solves t6905 goal := N6905.conclusion
theorem solve6904 : AffineWireTree.Solves t6904 goal := N6904.conclusion
theorem solve6903 : AffineWireTree.Solves t6903 goal := N6903.conclusion
theorem solve6902 : AffineWireTree.Solves t6902 goal := AffineWireTree.combine t6902 l6902 goal solve6903 solve6904
theorem solve6901 : AffineWireTree.Solves t6901 goal := AffineWireTree.combine t6901 l6901 goal solve6902 solve6905
theorem solve6900 : AffineWireTree.Solves t6900 goal := N6900.conclusion
theorem solve6899 : AffineWireTree.Solves t6899 goal := N6899.conclusion
theorem solve6898 : AffineWireTree.Solves t6898 goal := AffineWireTree.combine t6898 l6898 goal solve6899 solve6900
theorem solve6897 : AffineWireTree.Solves t6897 goal := AffineWireTree.combine t6897 l6897 goal solve6898 solve6901
theorem solve6896 : AffineWireTree.Solves t6896 goal := N6896.conclusion
theorem solve6895 : AffineWireTree.Solves t6895 goal := N6895.conclusion
theorem solve6894 : AffineWireTree.Solves t6894 goal := N6894.conclusion
theorem solve6893 : AffineWireTree.Solves t6893 goal := AffineWireTree.combine t6893 l6893 goal solve6894 solve6895
theorem solve6892 : AffineWireTree.Solves t6892 goal := AffineWireTree.combine t6892 l6892 goal solve6893 solve6896
theorem solve6891 : AffineWireTree.Solves t6891 goal := AffineWireTree.combine t6891 l6891 goal solve6892 solve6897
theorem solve6890 : AffineWireTree.Solves t6890 goal := AffineWireTree.combine t6890 l6890 goal solve6891 solve6906
theorem solve6889 : AffineWireTree.Solves t6889 goal := AffineWireTree.combine t6889 l6889 goal solve6890 solve6907
theorem solve6888 : AffineWireTree.Solves t6888 goal := AffineWireTree.combine t6888 l6888 goal solve6889 solve6922
theorem solve6887 : AffineWireTree.Solves t6887 goal := N6887.conclusion
theorem solve6886 : AffineWireTree.Solves t6886 goal := N6886.conclusion
theorem solve6885 : AffineWireTree.Solves t6885 goal := AffineWireTree.combine t6885 l6885 goal solve6886 solve6887
theorem solve6884 : AffineWireTree.Solves t6884 goal := N6884.conclusion
theorem solve6883 : AffineWireTree.Solves t6883 goal := N6883.conclusion
theorem solve6882 : AffineWireTree.Solves t6882 goal := N6882.conclusion
theorem solve6881 : AffineWireTree.Solves t6881 goal := AffineWireTree.combine t6881 l6881 goal solve6882 solve6883
theorem solve6880 : AffineWireTree.Solves t6880 goal := AffineWireTree.combine t6880 l6880 goal solve6881 solve6884
theorem solve6879 : AffineWireTree.Solves t6879 goal := AffineWireTree.combine t6879 l6879 goal solve6880 solve6885
theorem solve6878 : AffineWireTree.Solves t6878 goal := AffineWireTree.combine t6878 l6878 goal solve6879 solve6888
theorem solve6877 : AffineWireTree.Solves t6877 goal := AffineWireTree.combine t6877 l6877 goal solve6878 solve6931
theorem solve6876 : AffineWireTree.Solves t6876 goal := N6876.conclusion
theorem solve6875 : AffineWireTree.Solves t6875 goal := N6875.conclusion
theorem solve6874 : AffineWireTree.Solves t6874 goal := N6874.conclusion
theorem solve6873 : AffineWireTree.Solves t6873 goal := N6873.conclusion
theorem solve6872 : AffineWireTree.Solves t6872 goal := AffineWireTree.combine t6872 l6872 goal solve6873 solve6874
theorem solve6871 : AffineWireTree.Solves t6871 goal := AffineWireTree.combine t6871 l6871 goal solve6872 solve6875
theorem solve6870 : AffineWireTree.Solves t6870 goal := AffineWireTree.combine t6870 l6870 goal solve6871 solve6876
theorem solve6869 : AffineWireTree.Solves t6869 goal := N6869.conclusion
theorem solve6868 : AffineWireTree.Solves t6868 goal := N6868.conclusion
theorem solve6867 : AffineWireTree.Solves t6867 goal := N6867.conclusion
theorem solve6866 : AffineWireTree.Solves t6866 goal := AffineWireTree.combine t6866 l6866 goal solve6867 solve6868
theorem solve6865 : AffineWireTree.Solves t6865 goal := AffineWireTree.combine t6865 l6865 goal solve6866 solve6869
theorem solve6864 : AffineWireTree.Solves t6864 goal := N6864.conclusion
theorem solve6863 : AffineWireTree.Solves t6863 goal := N6863.conclusion
theorem solve6862 : AffineWireTree.Solves t6862 goal := N6862.conclusion
theorem solve6861 : AffineWireTree.Solves t6861 goal := AffineWireTree.combine t6861 l6861 goal solve6862 solve6863
theorem solve6860 : AffineWireTree.Solves t6860 goal := AffineWireTree.combine t6860 l6860 goal solve6861 solve6864
theorem solve6859 : AffineWireTree.Solves t6859 goal := AffineWireTree.combine t6859 l6859 goal solve6860 solve6865
theorem solve6858 : AffineWireTree.Solves t6858 goal := N6858.conclusion
theorem solve6857 : AffineWireTree.Solves t6857 goal := N6857.conclusion
theorem solve6856 : AffineWireTree.Solves t6856 goal := AffineWireTree.combine t6856 l6856 goal solve6857 solve6858
theorem solve6855 : AffineWireTree.Solves t6855 goal := N6855.conclusion
theorem solve6854 : AffineWireTree.Solves t6854 goal := AffineWireTree.combine t6854 l6854 goal solve6855 solve6856
theorem solve6853 : AffineWireTree.Solves t6853 goal := N6853.conclusion
theorem solve6852 : AffineWireTree.Solves t6852 goal := AffineWireTree.combine t6852 l6852 goal solve6853 solve6854
theorem solve6851 : AffineWireTree.Solves t6851 goal := AffineWireTree.combine t6851 l6851 goal solve6852 solve6859
theorem solve6850 : AffineWireTree.Solves t6850 goal := AffineWireTree.combine t6850 l6850 goal solve6851 solve6870
theorem solve6849 : AffineWireTree.Solves t6849 goal := N6849.conclusion
theorem solve6848 : AffineWireTree.Solves t6848 goal := N6848.conclusion
theorem solve6847 : AffineWireTree.Solves t6847 goal := AffineWireTree.combine t6847 l6847 goal solve6848 solve6849
theorem solve6846 : AffineWireTree.Solves t6846 goal := N6846.conclusion
theorem solve6845 : AffineWireTree.Solves t6845 goal := N6845.conclusion
theorem solve6844 : AffineWireTree.Solves t6844 goal := N6844.conclusion
theorem solve6843 : AffineWireTree.Solves t6843 goal := AffineWireTree.combine t6843 l6843 goal solve6844 solve6845
theorem solve6842 : AffineWireTree.Solves t6842 goal := AffineWireTree.combine t6842 l6842 goal solve6843 solve6846
theorem solve6841 : AffineWireTree.Solves t6841 goal := AffineWireTree.combine t6841 l6841 goal solve6842 solve6847
theorem solve6840 : AffineWireTree.Solves t6840 goal := AffineWireTree.combine t6840 l6840 goal solve6841 solve6850
theorem solve6839 : AffineWireTree.Solves t6839 goal := AffineWireTree.combine t6839 l6839 goal solve6840 solve6877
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

theorem solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1.H3 := by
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
    have v5985 : Valid t5985 x := by
      refine push_valid 38 t3089 ⟨negLinear l3089, true⟩ x v3089 ?_
      change 0 < evalLinear (negLinear l3089) x
      rw [evalLinear_neg, e3089]
      exact neg_pos.mpr (hneg 3406 (by decide))
    have e5985 : evalLinear l5985 x = signedMass w 4819 := eval_mask w 4819 l5985 (by decide +kernel)
    have v5986 : Valid t5986 x := by
      refine push_valid 38 t5985 ⟨l5985, false⟩ x v5985 ?_
      change 0 ≤ evalLinear l5985 x
      rw [e5985]
      exact hpos 4819 (by decide)
    have e5986 : evalLinear l5986 x = signedMass w 6739 := eval_mask w 6739 l5986 (by decide +kernel)
    have v6680 : Valid t6680 x := by
      refine push_valid 38 t5986 ⟨negLinear l5986, true⟩ x v5986 ?_
      change 0 < evalLinear (negLinear l5986) x
      rw [evalLinear_neg, e5986]
      exact neg_pos.mpr (hneg 6739 (by decide))
    have e6680 : evalLinear l6680 x = signedMass w 3207 := eval_mask w 3207 l6680 (by decide +kernel)
    have v6681 : Valid t6681 x := by
      refine push_valid 38 t6680 ⟨l6680, false⟩ x v6680 ?_
      change 0 ≤ evalLinear l6680 x
      rw [e6680]
      exact hpos 3207 (by decide)
    have e6681 : evalLinear l6681 x = signedMass w 5835 := eval_mask w 5835 l6681 (by decide +kernel)
    have v6839 : Valid t6839 x := by
      refine push_valid 38 t6681 ⟨negLinear l6681, true⟩ x v6681 ?_
      change 0 < evalLinear (negLinear l6681) x
      rw [evalLinear_neg, e6681]
      exact neg_pos.mpr (hneg 5835 (by decide))
    exact solve6839 x (fun j => hw.nonneg _) (weights_mass w hw) v6839
  obtain ⟨s, h0, hm, he⟩ := hs
  refine ⟨s, h0, hm, ?_⟩
  rw [quadratic_eq_classical] at he
  exact he
end W113Vega13.PhysicalCase

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1.H3 := W113Vega13.PhysicalCase.solution
