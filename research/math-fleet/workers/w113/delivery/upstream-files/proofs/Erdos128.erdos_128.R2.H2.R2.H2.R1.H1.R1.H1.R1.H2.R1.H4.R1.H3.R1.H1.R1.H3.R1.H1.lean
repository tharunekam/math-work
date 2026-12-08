import OMAReductions.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H3_R1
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
def t1794 := AffineClosure.positive t1793 l1793
def l1794 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,1]
def t1795 := AffineClosure.positive t1794 l1794
def l1795 : Linear 13 := ![-1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,1]
def t1871 := AffineClosure.negative t1795 l1795
def l1871 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,1,-1,-1,1]
def t1959 := AffineClosure.negative t1871 l1871
def l1959 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,-1]
def t1960 := AffineClosure.positive t1959 l1959
def l1960 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,-1]
def t1961 := AffineClosure.positive t1960 l1960
def l1961 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,-1]
def t1962 := AffineClosure.positive t1961 l1961
def l1962 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,-1,-1,1,1,1]
def t1963 := AffineClosure.positive t1962 l1962
def t1964 := AffineClosure.negative t1962 l1962
def l1964 : Linear 13 := ![1,-1,1,-1,-1,-1,-1,1,-1,-1,1,1,-1]
def t1965 := AffineClosure.positive t1964 l1964
def l1965 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,-1,1,1,1]
def t1966 := AffineClosure.positive t1965 l1965
def t1967 := AffineClosure.negative t1965 l1965
def t1968 := AffineClosure.negative t1964 l1964
def l1968 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,-1,-1,1]
def t1969 := AffineClosure.positive t1968 l1968
def l1969 : Linear 13 := ![-1,1,1,-1,-1,-1,1,-1,1,-1,-1,1,1]
def t1970 := AffineClosure.positive t1969 l1969
def l1970 : Linear 13 := ![1,1,1,-1,-1,-1,1,-1,-1,-1,1,1,-1]
def t1971 := AffineClosure.positive t1970 l1970
def t1972 := AffineClosure.negative t1970 l1970
def l1972 : Linear 13 := ![-1,-1,1,1,-1,1,-1,-1,1,-1,1,1,-1]
def t1973 := AffineClosure.positive t1972 l1972
def t1974 := AffineClosure.negative t1972 l1972
def t1975 := AffineClosure.negative t1969 l1969
def l1975 : Linear 13 := ![1,1,1,1,-1,-1,1,-1,-1,-1,1,1,-1]
def t1976 := AffineClosure.positive t1975 l1975
def t1977 := AffineClosure.negative t1975 l1975
def l1977 : Linear 13 := ![-1,1,1,1,-1,1,-1,1,-1,-1,-1,-1,1]
def t1978 := AffineClosure.positive t1977 l1977
def t1979 := AffineClosure.negative t1977 l1977
def l1979 : Linear 13 := ![-1,-1,1,-1,1,1,1,-1,1,-1,-1,-1,1]
def t1980 := AffineClosure.positive t1979 l1979
def t1981 := AffineClosure.negative t1979 l1979
def l1981 : Linear 13 := ![-1,-1,1,1,-1,1,1,1,1,-1,1,-1,1]
def t1982 := AffineClosure.positive t1981 l1981
def t1983 := AffineClosure.negative t1981 l1981
def l1983 : Linear 13 := ![-1,1,1,1,-1,-1,1,-1,1,-1,1,1,-1]
def t1984 := AffineClosure.positive t1983 l1983
def t1985 := AffineClosure.negative t1983 l1983
def t1986 := AffineClosure.negative t1968 l1968
def l1986 : Linear 13 := ![1,1,1,1,-1,-1,1,-1,-1,-1,1,1,-1]
def t1987 := AffineClosure.positive t1986 l1986
def t1988 := AffineClosure.negative t1986 l1986
def l1988 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,-1,1,-1]
def t1989 := AffineClosure.positive t1988 l1988
def l1989 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,1,-1,1,1]
def t1990 := AffineClosure.positive t1989 l1989
def l1990 : Linear 13 := ![-1,-1,1,-1,1,1,1,-1,1,-1,-1,-1,-1]
def t1991 := AffineClosure.positive t1990 l1990
def t1992 := AffineClosure.negative t1990 l1990
def t1993 := AffineClosure.negative t1989 l1989
def t1994 := AffineClosure.negative t1988 l1988
def l1994 : Linear 13 := ![-1,-1,1,1,1,1,1,-1,1,-1,-1,-1,1]
def t1995 := AffineClosure.positive t1994 l1994
def t1996 := AffineClosure.negative t1994 l1994
def t1997 := AffineClosure.negative t1961 l1961
def l1997 : Linear 13 := ![-1,1,1,-1,-1,-1,-1,1,1,-1,1,1,-1]
def t1998 := AffineClosure.positive t1997 l1997
def l1998 : Linear 13 := ![1,1,1,-1,-1,-1,1,-1,-1,-1,1,1,-1]
def t1999 := AffineClosure.positive t1998 l1998
def t2000 := AffineClosure.negative t1998 l1998
def l2000 : Linear 13 := ![1,1,1,1,-1,-1,1,-1,-1,-1,1,1,-1]
def t2001 := AffineClosure.positive t2000 l2000
def t2002 := AffineClosure.negative t2000 l2000
def l2002 : Linear 13 := ![-1,1,1,1,-1,1,-1,1,-1,-1,1,-1,-1]
def t2003 := AffineClosure.positive t2002 l2002
def t2004 := AffineClosure.negative t2002 l2002
def l2004 : Linear 13 := ![-1,1,1,1,-1,1,-1,1,-1,-1,1,-1,1]
def t2005 := AffineClosure.positive t2004 l2004
def t2006 := AffineClosure.negative t2004 l2004
def l2006 : Linear 13 := ![-1,-1,1,1,1,-1,1,-1,1,-1,-1,1,1]
def t2007 := AffineClosure.positive t2006 l2006
def t2008 := AffineClosure.negative t2006 l2006
def t2009 := AffineClosure.negative t1997 l1997
def l2009 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,-1,1,1,-1]
def t2010 := AffineClosure.positive t2009 l2009
def t2011 := AffineClosure.negative t2009 l2009
def t2012 := AffineClosure.negative t1960 l1960
def l2012 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,-1]
def t2013 := AffineClosure.positive t2012 l2012
def l2013 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,-1,1]
def t2014 := AffineClosure.positive t2013 l2013
def t2015 := AffineClosure.negative t2013 l2013
def l2015 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,1,-1,1,1,-1]
def t2016 := AffineClosure.positive t2015 l2015
def t2017 := AffineClosure.negative t2015 l2015
def t2018 := AffineClosure.negative t2012 l2012
def l2018 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,1,-1,1,-1]
def t2019 := AffineClosure.positive t2018 l2018
def l2019 : Linear 13 := ![1,1,1,-1,-1,-1,1,-1,-1,-1,1,1,-1]
def t2020 := AffineClosure.positive t2019 l2019
def t2021 := AffineClosure.negative t2019 l2019
def t2022 := AffineClosure.negative t2018 l2018
def l2022 : Linear 13 := ![-1,1,1,-1,-1,1,-1,1,-1,-1,1,-1,1]
def t2023 := AffineClosure.positive t2022 l2022
def t2024 := AffineClosure.negative t2022 l2022
end W113Vega13.C04

namespace W113Vega13.C04.N1963
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1963
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1963.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0xe8c0214,0x1110010000112,[.raw 2 0x15f7fd7 8 0x132020c04012802]⟩,⟨2,0xf9ab9be,0x1110010002110,[.raw 2 0x15f7fd7 6 0x13502012802]⟩,⟨2,0x7c5f7c0,0x110010000112,[.raw 2 0x35f7fd7 8 0x132020128020c04]⟩,⟨2,0x20a7080,0x1210010001110,[.raw 2 0x1df7f57 15 0x1350202330131012d01280125020b]⟩,⟨2,0x9537202,0x1011010000211,[.raw 2 0x1d77ff5 11 0x12e021930012b01261907]⟩,⟨2,0x433f6db,0x101001010021,[.raw 2 0x377ddfd 17 0x133020535142402200219021604140f0d]⟩,⟨2,0x59b5011,0x1010110101120,[.raw 2 0x1dd775f 17 0x535142402200219021604140f0d013302]⟩,⟨2,0x80ed00,0x100101111200,[.raw 2 0x37dd57f 11 0x1930012b01261907012e02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1963.length) := [(0xdeec5,0,0),(0x1bd8f5,0,1),(0x1bd687,0,2),(0x1bd8dc,0,3),(0x1bdc4a,0,4),(0x1bd5b9,0,5),(0x1bda5e,0,6),(0x1bd81d,0,7),(0x1bd6b6,0,8),(0x1bd6d8,0,9),(0x1bd915,0,10),(0x1bdb6a,0,11),(0x1bd7ca,0,12),(0xdee90,1,1),(0x1bdcfd,1,2),(0x1bd7d7,1,3),(0x1bd87b,1,4),(0x1bd5e4,1,5),(0x1bd859,1,6),(0x1bd8a8,1,7),(0x1bd6b8,1,8),(0x1bd6d5,1,9),(0x1bd887,1,10),(0x1bd7de,1,11),(0x1bd70b,1,12),(0xdeed7,2,2),(0x1bd7c7,2,3),(0x1bd5c5,2,4),(0x1bd838,2,5),(0x1bd6f7,2,6),(0x1bd84a,2,7),(0x1bd849,2,8),(0x1bd832,2,9),(0x1bd86c,2,10),(0x1bd76b,2,11),(0x1bd80a,2,12),(0xdec88,3,3),(0x1bd972,3,4),(0x1bd919,3,5),(0x1bd954,3,6),(0x1bd955,3,7),(0x1bd928,3,8),(0x1bd914,3,9),(0x1bd917,3,10),(0x1bd8f8,3,11),(0x1bd941,3,12),(0x18216038,3,20),(0x88e9fee,3,22),(0x111f5e5b,3,23),(0x1320c384,3,24),(0xdebb1,4,4),(0x1bda15,4,5),(0x1bd824,4,6),(0x1bd6bb,4,7),(0x1bd946,4,8),(0x1bd92e,4,9),(0x1bd8db,4,10),(0x1bdbe2,4,11),(0x1bd949,4,12),(0xdedcc,5,5),(0x1bd91d,5,6),(0x1bda25,5,7),(0x1bd978,5,8),(0x1bd976,5,9),(0x1bd935,5,10),(0x1bd7d2,5,11),(0x1bd983,5,12),(0xdecf1,6,6),(0x1bdad1,6,7),(0x1bd993,6,8),(0x1bd9a1,6,9),(0x1bd8e5,6,10),(0x1bd7d6,6,11),(0x1bd980,6,12),(0xde9e16,6,20),(0x9b85a6e,6,24),(0x17bce9b8,6,25),(0xb8e44f6,6,29),(0x5d7aa912,6,36),(0xac124577,6,53),(0xdef1f,7,7),(0x1bda86,7,8),(0x1bda9b,7,9),(0x3a50d3e74,7,10),(0x1bd3d7,7,11),(0x1bd9c8,7,12),(0xded3d,8,8),(0x1bda66,8,9),(0x1bd914,8,10),(0x1bd73e,8,11),(0x1bda04,8,12),(0xded4a,9,9),(0x1bd90e,9,10),(0x1bd73a,9,11),(0x1bda13,9,12),(0xdec62,10,10),(0x1bd90f,10,11),(0x1bd8ef,10,12),(0x27b7af4,10,25),(0x528f2148,10,32),(0x9d942808,10,36),(0x27278961d,10,40),(0x16cdea92,10,44),(0x1ad513421,10,49),(0x6228d5e,10,50),(0x259e3f50b,10,51),(0xe2cf66f8,10,52),(0x1e88f5403,10,53),(0xdef0e,11,11),(0x1bd7f6,11,12),(0x8edaee5,11,43),(0xdeccc,12,12),(0x530ec66,12,20),(0xc9ab7bb,12,24),(0x23e84a8e,12,25),(0x685bffe,12,36),(0x15c042a,12,39),(0x88f1a67d,12,40),(0x78eb5dcb,12,52),(0x327241a,13,43),(0x1f6a9a,14,43),(0x49e8e4,15,43),(0x1930e35,17,43),(0x24316a,19,43),(0x4fb41c04,20,36),(0x12c682d6,20,46),(0x138ff76f,20,53),(0x26f4f221,21,36),(0xd868f89,21,53),(0x7c96ee,22,39),(0x1430c9db,22,52),(0x20700ba,23,23),(0xb7b5a77,23,25),(0x120ea70,23,53),(0x11f3a772,24,35),(0x147703e5,25,35),(0x21884b2,25,36),(0xf5de5d,25,43),(0xf4da748,25,45),(0x21311d42,25,46),(0xa8aed40,25,53),(0x643725,27,43),(0xf47c9b5,29,35),(0x389b4ae,29,44),(0x13b7ac1,29,51),(0xff958,30,43),(0x2012f2ae,32,35),(0x3449d765,32,36),(0x7ec315f,32,53),(0x482fb0d,33,53),(0x15bf7d4a,34,40),(0x4a15c4,35,38),(0x3d13cec,35,39),(0x196855c,36,43),(0x414c1bd5,36,45),(0x6209a77,36,46),(0x374da3e,36,47),(0x505201e,36,53),(0x1c7377d9,37,40),(0xf91870,40,41),(0xa4f07d4,40,46),(0x2bf8040c,40,49),(0x1ec96a,43,43),(0x63e52f2,43,49),(0x4e5f16e,43,53),(0x14cfbaf9,45,52),(0x519a186b,45,53),(0xb9cfc75,51,51),(0x1f5deac3,52,52)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x5f45e,![24,13,-13,4,-40,20,-21,-33,9,9,-4,29,5]),(0x190f1a,![28,6,-9,0,7,-8,-11,-38,-12,-12,0,40,-7]),(0x79c39,![1,2,3,0,-9,-40,2,-12,28,28,0,2,16]),(0x768d9,![40,17,-10,0,12,-34,25,32,-14,-14,0,-15,-9])]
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
theorem conclusion : AffineWireTree.Solves t1963 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1963

namespace W113Vega13.C04.N1966
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1966
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1966.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x78c6895d49ed56f24064,0x101001020011,[.raw 2 0x377dff5 23 0x13302053705360a2402200219041802140a0a0a030a13]⟩,⟨2,0xaab0f02de8e3738f8b3a,0x101001010021,[.raw 2 0x377ddfd 30 0x1330232373236012b012701c82432230a2014190a183c14019603019617]⟩,⟨2,0x7c9ddc1161371cf27f58,0x201001010011,[.raw 2 0x3f7ddf5 32 0x1330201af3601270426322432221e201e171e141e125a1001c80c320302de19]⟩,⟨2,0x11f6e8bb59831a3f6c56,0x1201001010011,[.raw 2 0x1f7ddf5 8 0x12f020131020304]⟩,⟨2,0x618dd5038bd7a4b76612,0x1110010201110,[.raw 2 0x15f7f57 23 0x19371936012b012764230a181e100a0d64036413013502]⟩,⟨2,0xe4b234c79c9e73d8501c,0x201001011011,[.raw 2 0x3f7dd75 10 0x1330203040131020c04]⟩,⟨2,0x58063a1e9eb15c7fb6fc,0x1201001011011,[.raw 2 0x1f7dd75 8 0x12f020304013102]⟩,⟨2,0x5508ff48bce5bec8dfc8,0x1210001010011,[.raw 2 0x1dfddf5 25 0x13702143614330a30052801270a240a22081804140a031415]⟩,⟨2,0x1f23b2d890d34cda4426,0x111001020011,[.raw 2 0x357dff5 30 0x133020a0432373236012b012701c82432230a2014194618019603019615]⟩,⟨2,0x4964dee42cb90b5e3d02,0x1110001010012,[.raw 2 0x15fddf7 38 0x1370203f43601c8330c2b02c52807270196240196222818781778142812141001960303901b]⟩,⟨2,0x7b962d9811115401ec5a,0x1110010000112,[.raw 2 0x15f7fd7 31 0x4b3701a036502f502e0a2d032b021f02191c174210020e040d01fa19012802]⟩,⟨2,0x8806fb3767f0ec5407ac,0x1110010001112,[.raw 2 0x15f7f57 28 0x1e3737361e2f192e012b021f02180a170216161001a0035517013502]⟩,⟨2,0x88c4e5f68580c63a3d46,0x1000110121100,[.raw 2 0x1fd775f 30 0x32373236012b012701c82432230a20141946180196030196150133020a04]⟩,⟨2,0x2cd93b98feb456910e9a,0x111021000011,[.raw 2 0x357dff5 28 0x12c0232373236012b012701c82432230a2014194618019603019615]⟩,⟨2,0x160bd73bb509486cd808e,0x110001000211,[.raw 2 0x35fdff5 33 0x19371936012b19280127190b012a0229032614210a1f1e1a66180a140a12029813]⟩,⟨2,0x194b44b7ae7fdeccbe34,0x201110100100,[.raw 2 0x3f577df 23 0x14360f35143301270a240a220818041014110137020304]⟩,⟨2,0x50a04ca3a6a76a49b972,0x100101111200,[.raw 2 0x37dd57f 11 0x1930012b01261907012e02]⟩,⟨2,0x2c2cee9a18e7902145ae,0x1101210001,[.raw 2 0x3f5ddfd 23 0x1350219371936012b012764230a181e100a0d64036413]⟩,⟨2,0x3d1c62530219540edc00,0x1011010000112,[.raw 2 0x1d77fd7 6 0x12e02013002]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1966.length) := [(0x108fac52f9e337b19b068,3,42),(0x867490cfe6fc31b6e28c,14,55),(0x423bcc50e424891b8370,15,32),(0xcd1bb71a10d982a4a9c6,15,54),(0x1111e3b05c202dccd1f88,16,16),(0x3864fafab650340ade58,16,48),(0x1764f9f4604522fdc82,17,43),(0x1e67a9cc6474c21a7e84,18,22),(0x248b08a5050b5ebcc5fc,18,25),(0x134a49d081b291141af8,18,43),(0x445ca9acec2bd1b13fe20,19,55),(0x1358ffc0b252cbb0811c,20,23),(0x139d3367c11770794930,20,25),(0xcb1149c79b7162e0f94,20,39),(0x527efbf4c38e6226eb0e,20,54),(0x4cd152d6acfef03f3430,21,29),(0x2600b09f8cfa476af4448,21,44),(0xb34178943e24a26a1dda,21,54),(0x1e67a9cc6474c21a7e84,22,22),(0x8402b4c7956c782353c,22,39),(0x50263d141fa83f292f6,22,42),(0x12977bf463cc1e00db7a,22,43),(0xcbd1efec89cf6c7aff72,22,54),(0x8871540620c61a9e174,23,41),(0xf4ac7f8721660b0d3870,24,24),(0xb4d1a497c954e7ede4a,24,38),(0xf86cc2bc68bd82bf0b2,24,43),(0x7a6719a249d9744c9fc,25,29),(0x185859c27d91fa11f418,25,38),(0x285b1a4a7de1d7e1ba8,25,39),(0x2ed2b513b9d7927392fc,25,42),(0x5f51927c1fb7aa909124,28,28),(0x36101aa46d27c5697fa8,29,29),(0x3341b4650a4aba4bfe90,29,39),(0x29aad941a02d33e2c66d8,29,40),(0xf7e7496cd43d4d5cd56,29,43),(0x21cc14e0259e8f4ea620,29,44),(0x2317c3ae520805a751d66,29,51),(0x948294adf2cca1a670c4,30,32),(0xd56ce24c4b548926bac,30,39),(0x1ead535d67053299cc966,30,54),(0x9d7e269a2d4c7599a234,31,32),(0x5f0673780a3be33f7a8,31,39),(0x1f708ce61410ddf090100,31,55),(0x112874d9c1e68c676c42,32,38),(0x151900f8adcbb75675f36,32,48),(0x2f8b20729a3dedf1b3b0,32,51),(0xb6209d3fbac779d0b48e,32,54),(0x4100bbeb25a48cf35232c,33,54),(0xc37ef3601ae8a92aff6,34,43),(0x2b8256f57cf1603b2108,35,42),(0x24a7e3a191bef1a26db6,36,39),(0x116a70373cdaf0de64280,36,42),(0x1e99dabf9b425835efe,38,43),(0xd1e276c2054f32b02c9,38,54),(0x1fe6128901baf22aaf21,38,55),(0x2f264e60b08efec0fe0d,39,40),(0x3ae31e5d7e54d21e177,39,41),(0x33c2b4c5c9eed73c8b9,39,43),(0x14dca205cbb4ca0a03ff,39,44),(0x9586149550bee18e7248,40,41),(0xda379b90ae836b8e2fc,40,42),(0xffbd4990ce786292ff,41,43),(0x4a5692634b3e84debb2a,41,53),(0x927e0ed7b7c337ad69b7,41,54),(0x34c66208826eeab85d3,41,55),(0x85b434c69b106c2d3c4,42,43),(0x7c3a8f637da51e07653,42,44),(0x2005a215ff5e66d74c85,42,52),(0x14301bc47981b7f9fbba,42,55),(0x1d705f02fafad4e136c9,43,47),(0xd44bb02438c9fb3c544,43,51),(0x403512f14d5a840740e,43,54)]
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
theorem conclusion : AffineWireTree.Solves t1966 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1966

namespace W113Vega13.C04.N1967
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1967
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1967.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x52c41,0x102001010011,[.raw 2 0x37fddf5 10 0x133020137020c020a06]⟩,⟨2,9169,0x210110100100,[.raw 2 0x3dd77df 8 0x13102012f020304]⟩,⟨2,97051,0x210110101100,[.raw 2 0x3dd775f 8 0x131020304012f02]⟩,⟨2,0x20679,0x1210110100100,[.raw 2 0x1dd77df 10 0x131020c040133020304]⟩,⟨2,0x25d09,0x1110010000112,[.raw 2 0x15f7fd7 26 0x6436322f052d022b642414161610020e160d5a0c019b15012802]⟩,⟨2,68919,0x1011010000211,[.raw 2 0x1d77ff5 11 0x12e021930012b01261907]⟩,⟨2,79045,0x100101111200,[.raw 2 0x37dd57f 11 0x1930012b01261907012e02]⟩,⟨2,0x1c6c0,0x110010000112,[.raw 2 0x35f7fd7 8 0x132020128020c04]⟩,⟨2,2774,0x110010001112,[.raw 2 0x35f7f57 10 0x1320203040135020c04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1967.length) := [(8448,0,0),(18415,0,1),(18051,0,2),(17285,0,3),(16937,0,4),(16944,0,5),(17022,0,6),(16725,0,7),(17018,0,8),(17078,0,9),(17027,0,10),(17268,0,11),(17038,0,12),(8679,1,1),(16980,1,2),(16320,1,3),(17256,1,4),(17047,1,5),(17378,1,6),(16938,1,7),(17287,1,8),(17125,1,9),(17341,1,10),(17803,1,11),(17108,1,12),(8680,2,2),(16325,2,3),(17385,2,4),(17294,2,5),(17344,2,6),(17584,2,7),(17256,2,8),(17086,2,9),(17347,2,10),(17165,2,11),(17153,2,12),(8917,3,3),(17533,3,4),(17540,3,5),(17516,3,6),(17555,3,7),(17553,3,8),(17602,3,9),(17542,3,10),(17523,3,11),(17586,3,12),(26158,3,13),(0x10b01c,3,21),(0x518db,3,22),(0x9b127,3,32),(0x482ab,3,33),(89350,3,44),(0x237f2,3,47),(8674,4,4),(17351,4,5),(17271,4,6),(17352,4,7),(17260,4,8),(17287,4,9),(17269,4,10),(17086,4,11),(17303,4,12),(0x4a98a,4,54),(8717,5,5),(17258,5,6),(17526,5,7),(17325,5,8),(17326,5,9),(17277,5,10),(17056,5,11),(17364,5,12),(0x670342,5,36),(8617,6,6),(17226,6,7),(17255,6,8),(17299,6,9),(17233,6,10),(17210,6,11),(17285,6,12),(0x8e044,6,13),(0x22829,6,15),(0xe0bad,6,16),(0x1205c5,6,29),(0x4be9d,6,32),(8901,7,7),(17284,7,8),(17327,7,9),(17297,7,10),(16695,7,11),(17358,7,12),(8644,8,8),(17345,8,9),(17272,8,10),(17261,8,11),(17333,8,12),(8691,9,9),(17326,9,10),(17322,9,11),(17373,9,12),(8618,10,10),(17213,10,11),(17282,10,12),(0x1e0c93,10,13),(0xdecbd,10,16),(0x172474,10,20),(0x4bbc2,10,24),(0x36743,10,25),(26169,10,39),(0xecf14,10,47),(0x3ce2c5,10,54),(0x361df4,10,55),(8857,11,11),(17269,11,12),(46191,11,43),(0xf2019,12,12),(0x128ec5,12,20),(0xc85da,12,24),(0x3a0d8d,12,25),(43836,12,38),(82053,12,39),(0xdf542,13,40),(23791,13,43),(0x35552,13,54),(24195,14,43),(0x6aa6b,15,54),(16548,16,43),(0x3d8d3,16,54),(3327,19,43),(0xcf3e8,20,40),(13977,20,43),(43642,20,54),(0x6246d,21,36),(0x6f761,21,54),(0x69556,22,36),(1074,22,43),(0x23acd,22,54),(0x81ebf,24,35),(11826,24,43),(2957,24,53),(0x1d365,25,32),(0x164cee,25,35),(0x26d3c,25,36),(32949,25,39),(0x38ca5,25,40),(0x21040,25,53),(0x8f4f8,25,54),(0x6faaa,29,35),(0x18976,29,40),(0x39fbc,29,53),(98832,32,32),(0x6b621,32,35),(0x738bd,32,36),(6131,32,39),(0x41999,32,54),(0x68415,34,35),(0xbc352,34,40),(60600,34,43),(49990,34,54),(0x25a68,35,36),(0x2266e8,35,55),(69047,36,38),(0x10a5de,36,45),(0x270db,36,53),(76687,36,55),(2488,39,43),(1538,42,43),(3668,43,50),(24172,43,54),(0x16b41a,47,54),(47728,53,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x59fa1,![0,0,0,0,3,-2,2,-4,-1,-1,0,4,0]),(3382,![22,24,-23,0,-9,-14,1,-36,1,1,0,40,0])]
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
theorem conclusion : AffineWireTree.Solves t1967 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1967

namespace W113Vega13.C04.N1971
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1971
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1971.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x1668b61d,0x201001010011,[.raw 2 0x3f7ddf5 10 0x133020131020c020306]⟩,⟨2,0x287f869,0x1201001010011,[.raw 2 0x1f7ddf5 8 0x12f020131020304]⟩,⟨2,0x14ad7b77,0x1110010000112,[.raw 2 0x15f7fd7 8 0x132020c04012802]⟩,⟨2,0x23a084c,0x1110010001112,[.raw 2 0x15f7f57 10 0x132020c020306013502]⟩,⟨2,0x42c1894,0x1201001011011,[.raw 2 0x1f7dd75 8 0x12f020304013102]⟩,⟨2,0x5594ae,0x1210110101100,[.raw 2 0x1dd775f 10 0x131020c020306013302]⟩,⟨2,0x137a88,0x110001001211,[.raw 2 0x35fdf75 32 0x13902030419384b353231192f322e022b012901260a193c18140f0a0d01af19]⟩,⟨2,0x5848ca5,0x110010000112,[.raw 2 0x35f7fd7 8 0x132020128020c04]⟩,⟨2,0x1a8e348,0x110010001112,[.raw 2 0x35f7f57 10 0x1320203040135020c04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1971.length) := [(0x713e5,0,0),(0xe290b,0,1),(0xe2877,0,2),(0xe27f9,0,3),(0xe275e,0,4),(0xe2736,0,5),(0xe2825,0,6),(0xe27c2,0,7),(0xe27e8,0,8),(0xe2843,0,9),(0xe27d5,0,10),(0xe2883,0,11),(0xe27c3,0,12),(0x714fc,1,1),(0xe2ad4,1,2),(0xe2738,1,3),(0xe2895,1,4),(0xe249b,1,5),(0xe25ea,1,6),(0xe26a1,1,7),(0xe25e3,1,8),(0xe26da,1,9),(0xe270e,1,10),(0xe29b4,1,11),(0xe2976,1,12),(0x7124e,2,2),(0xe27d4,2,3),(0xe25ab,2,4),(0xe28f7,2,5),(0xe2a9c,2,6),(0xe281b,2,7),(0xe299d,2,8),(0xe28f8,2,9),(0xe2884,2,10),(0xe2702,2,11),(0xe23d9,2,12),(0x71418,3,3),(0xe288c,3,4),(0xe2835,3,5),(0xe2850,3,6),(0xe2837,3,7),(0xe2834,3,8),(0xe2846,3,9),(0xe281e,3,10),(0xe2817,3,11),(0xe2839,3,12),(0x412154c4,3,16),(0x20505a13,3,21),(0x128605ca,3,36),(0x5139799,3,39),(0x9558f5d,3,43),(0x6c62a979,3,46),(0x1f206627,3,49),(0x359ed4b8,3,57),(0x71261,4,4),(0xe2aee,4,5),(0xe2a49,4,6),(0xe2c52,4,7),(0xe2a39,4,8),(0xe27c6,4,9),(0xe291f,4,10),(0xe24f1,4,11),(0xe2501,4,12),(0x715e7,5,5),(0xe265d,5,6),(0xe2572,5,7),(0xe2688,5,8),(0xe26d5,5,9),(0xe27dd,5,10),(0xe298b,5,11),(0xe2a57,5,12),(0x71351,6,6),(0xe2809,6,7),(0xe26f8,6,8),(0xe26f1,6,9),(0xe27f8,6,10),(0xe2850,6,11),(0xe2a8e,6,12),(0x71102,7,7),(0xe26e6,7,8),(0xe2ad5,7,9),(0x350a871d5,7,10),(0xe2b4f,7,11),(0xe2957,7,12),(0x7137a,8,8),(0xe27dc,8,9),(0xe27b7,8,10),(0xe29ec,8,11),(0xe2a3d,8,12),(0x713cd,9,9),(0xe2802,9,10),(0xe27bd,9,11),(0xe29cd,9,12),(0x71401,10,10),(0xe2912,10,11),(0xe288d,10,12),(0xdeb9180,10,24),(0xca5d4d7,10,38),(0x78be79fa,10,44),(0x32136fbb,10,49),(0x5c4a8730,10,50),(0x4047919d,10,51),(0x301b3aa2,10,56),(0x7127d,11,11),(0xe2751,11,12),(0x7128f,12,12),(0xd3e1ed8,12,24),(0x26ad5bdb,12,25),(0xb9c12f8b,12,36),(0x667bd28,12,43),(0xe8e278,13,38),(0x41bf44,13,39),(0x3111f3cd,13,40),(0x1620d746,13,45),(0x12f903f0,13,52),(0x1590ad2f,13,53),(0x379e65f7,13,55),(0x240614d6,13,57),(0xe092af,15,57),(0x3d22bead,16,57),(0x1cd52915,22,36),(0x8b4a03,22,51),(0x6338874,23,35),(0x326e7c68,23,36),(0x5829a4,23,43),(0xaf2305c,25,37),(0x159450,25,38),(0x1b29f70,25,39),(0xef05f5c,25,55),(0x13da6c2a,28,35),(0x67edee,28,51),(0x7dbe51a,29,40),(0x66c2110,29,53),(0x1ac6a44c,29,57),(0x7c6200,32,37),(0x1f7457,32,38),(0x8ae5761,32,44),(0xba0255,32,49),(0x116a8107,32,50),(0x31eba263,34,53),(0x4d2b306d,34,57),(0x29ddcd54,35,36),(0x1299e7b,35,38),(0x39aa4961,35,45),(0x5b8ba8b,35,49),(0x468b3470,35,52),(0xe38551,36,36),(0x2dd4a83,36,38),(0x599cadb,36,39),(0x694d4d81,36,45),(0xa430ba04,36,49),(0x2f2b06b,37,43),(0x411ad4,38,43),(0x2fd80c6,39,51),(0xb186fd,43,46),(0x6ea96af,43,49),(0x8a0676d,43,55),(0x64935f9,43,57),(0x4a662b14,44,53),(0x13ccc84d,50,57),(0x25a6242,51,52),(0x36959cb,51,53),(0x2b2f103,51,57),(0x9af2f14,52,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x212e4,![12,40,-38,0,-36,28,-19,-39,24,26,-3,12,0]),(0x558d7,![1,12,-12,0,-27,6,19,40,11,-5,12,-23,-18]),(0x5213e,![3,4,9,0,-10,0,35,-31,-3,-40,32,34,-34]),(0x1d9524,![10,31,-22,0,-2,1,-3,-40,17,31,0,-10,-2]),(0x6c39d,![1,-24,40,0,29,-24,-18,8,-21,-19,0,1,32]),(0x14dcdf2,![1,1,0,0,-2,1,-2,4,1,-1,0,-4,1]),(0x1cc025,![7,9,5,0,-21,15,-23,40,14,-9,0,-40,12]),(0x17bdf4,![7,17,2,0,-10,-40,5,9,6,11,0,0,-1])]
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
theorem conclusion : AffineWireTree.Solves t1971 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1971

namespace W113Vega13.C04.N1973
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1973
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1973.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 25 → CachedRows.Data := ![⟨2,0x13af893f5733b0cb2b4c,0x210100101100,[.raw 2 0x3ddf75f 27 0x13a021939053805331e322d2f0126081f0a190217020d0a033717]⟩,⟨2,0x1019fd1fd1f02f6303b8da,0x110100201100,[.raw 2 0x35dff5f 24 0x13a0203290127022614210a1f1e1a66190a150a12029813]⟩,⟨2,0x1f9441620badde80fc638,0x1110201000110,[.raw 2 0x15fdfd7 12 0x138020a0401390134013006]⟩,⟨2,0x335fafbd51f5591a231d0,0x1110010000112,[.raw 2 0x15f7fd7 8 0x132020c04012802]⟩,⟨2,0x7a0a1894a4c4bfc4edd4,0x110010000112,[.raw 2 0x35f7fd7 8 0x132020128020c04]⟩,⟨2,0x66878bdae7475ce23940,0x1210100101100,[.raw 2 0x1ddf75f 10 0x13a020c040133020704]⟩,⟨2,0x111bd7094bc536cdbb914,0x1110210000110,[.raw 2 0x15f7fd7 12 0x13901380132020a08012802]⟩,⟨2,0xa66038d1b6e8e84e8c1f8,0x1002110101100,[.raw 2 0x1fd775f 14 0x13a013901370206080133020a04]⟩,⟨2,0x5e035de8afc4a176af206,0x1100101000120,[.raw 2 0x17ddfdf 18 0x1380201390134013302240223020a02030e]⟩,⟨2,0xa075611e8b9c66bad42ea,0x110020000111,[.raw 2 0x35fffd5 8 0x132020139020604]⟩,⟨2,0x24790e6544865661bfd9a,0x1001010100120,[.raw 2 0x1f777df 18 0x1390138013402230801330224020a020308]⟩,⟨2,0xfd42d3e8eaecb317a04c,0x1001010101120,[.raw 2 0x1f7775f 21 0x19391937012b012732233203320d01330224020a06]⟩,⟨2,0x1c71d2b57683967f6c964,0x1011010200110,[.raw 2 0x1d77fd7 14 0x139013801340223020a0a013002]⟩,⟨2,0xb9c5b38215fa5cc8ea6ec,0x210010000111,[.raw 2 0x3df7fd5 12 0x13202013a0139012f020608]⟩,⟨2,0x2a3a6c2ee873df2891fb0,0x1010110021,[.raw 2 0x3f775fd 18 0x13901340133022402230a0138020a020306]⟩,⟨2,0x1741ccecc91c95e884ea6,0x102001010011,[.raw 2 0x37fddf5 12 0x13302013a0139012e020608]⟩,⟨2,0x6097e622a26d52448370,0x1001011210011,[.raw 2 0x1f75df5 24 0x3290127022614210a1f1e1a66190a150a12029813013a02]⟩,⟨2,0x6c4086b096d6cda5426fc,0x1201011010011,[.raw 2 0x1f75df5 27 0x1939053805331e322d2f0126081f0a190217020d0a033717013a02]⟩,⟨2,0xc397d291d7d7d0f46dee,0x1010111021,[.raw 2 0x3f7757d 18 0x139013401330224022302030c0138020a04]⟩,⟨2,0x2d7b17cfde95cb512136,0x110200000111,[.raw 2 0x35fffd5 14 0x13a0133012e0224080139020604]⟩,⟨2,0x866800bb287cd650eeb12,0x110200101100,[.raw 2 0x35ff75f 36 0x13a0201e13901e13801af34322e162b022903c224141f6e1d141802b61701c80d068719]⟩,⟨2,0x2b0600488cb988ab5d040,0x1001010001211,[.raw 2 0x1f77f75 30 0x137020304193832353231192f322e012b012946200a190a0f0a0d019617]⟩,⟨2,0x27b9c1b13e1792ed26eec,0x110021000111,[.raw 2 0x35fdfd5 8 0x132020604013902]⟩,⟨2,0x35a84f2b2062d39b4ed64,0x101001011021,[.raw 2 0x377dd7d 18 0x13302030401390138013402240223020a0c]⟩,⟨2,0x3d4e8139db1ad5120d6be,0x201001011011,[.raw 2 0x3f7dd75 10 0x1330203040131020c04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1973.length) := [(0x32d0575592327f29057f40,3,15),(0x36c6c560db49e1bb3b1d80,3,16),(0x579408ee1b67884565468,3,26),(0xc2fbe315cb35ec19b4604,3,31),(0x6b0a13c5195e444a1eeca,3,42),(0x635304bc6af9ffd534cf4,6,39),(0x109c4dd2cb53c590f007c,10,31),(0x3e3373bcb098d5e166ee8,10,38),(0xad1dd7401da983f24e0,13,32),(0x29abdcd9ad49a21a2d003e,13,46),(0x10fdc0dd14e2e8384e3db4,15,32),(0x46a5b74a3c5aa73f983b2,15,50),(0x172b36c0e2b5351a9f66c4,15,55),(0x342d2fe7405ea9aac2b1c,16,32),(0x2199c0192b57d218d84de6,16,55),(0x29530e0d0a35148beccb8,19,56),(0xaef1301907436baa81c,20,23),(0x11704363a0c49ad321dd8c,20,55),(0x110318bb69956f33ff8adc,21,36),(0xcd753dee933bc26ed8a8,21,43),(0x151a376e0b74fab4d921f6,21,57),(0x826c63bf39fee35fdc04,22,43),(0x154cdbb91e8265afc0858,23,23),(0xc543c1120f6fc8c9da71c,23,25),(0x22dee0359f0a45089f6380,23,36),(0x14f63f882805eb2eccf50,23,43),(0xc43aaa378c6754022a2c6,23,52),(0x1cb3ef9e358f39d194bbae,23,57),(0x9a825e9571e26037e662,24,43),(0x1734817c77af4ff2f8a270,25,25),(0x2d0a3e108dca372a1690c4,25,52),(0x19a50b8f1d1c2e8475cd4,25,53),(0x2f7b42a71e0c731068f1e,27,52),(0x1ef359eec6e30b1beb91c,29,32),(0x10faf696551f8d03c650be,29,51),(0x2810fd94e5a4a578e079a,29,52),(0xe17bc66250cb2d951ad0,30,32),(0x1a77631be8bbd2fe3d8610,31,36),(0x14ba255ef13f3bb26917b8,31,52),(0x433d82112068f64e96e6,32,39),(0x625baafc81776e381748,32,41),(0xb5db62c2632c57da7f800,32,57),(0xfd2e3d31651edb1556fe,35,39),(0x284f6ff958ab5ccb2f50a,35,43),(0x18f31b3f7b23cce650c90,36,38),(0x285ed305fd97a8e79f58a,36,39),(0x4887658dcfe5d1b462922,36,42),(0x339b0bb8ff6406251f438,36,43),(0x43326305c64180f924b1,38,43),(0x22eac030b42e67806770a,38,52),(0xb6872f163eb29d2df52a,38,57),(0x19fae8f8a7fa7ac510aa3,39,40),(0xdff172c0b54bdd4db2e,39,43),(0x26886166f4cabebf7c13c,39,52),(0x4aee9d43ad10759bedf1a,41,52),(0x520a7e4b3f5a523885337,41,56),(0x6430c94a0c5d07befb00e,41,58),(0x17801310b0be40585821,43,43),(0x324c4b735b0f0da7bb38f,43,55),(0x2e5b438ef168f93242f81,43,56),(0x4d36ebc4c2bcb2a8788e3,43,58),(0xc0d3fa296994babbb84ed,45,56),(0x3cc99c21bcd1696630eca7,45,57),(0x3eb24a7305c11fdccc43ec,46,57),(0x21ef5a84b81cd77b57acb1,47,47),(0x3f21b1759a77f4c540cd61,50,50),(0x16c1f43973ce031a073789,53,53)]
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
theorem conclusion : AffineWireTree.Solves t1973 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1973

namespace W113Vega13.C04.N1974
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1974
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1974.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x32352,0x1110010000112,[.raw 2 0x15f7fd7 8 0x132020c04012802]⟩,⟨2,15718,0x1110010001112,[.raw 2 0x15f7f57 10 0x132020c020306013502]⟩,⟨2,0x344a4,0x1001010200110,[.raw 2 0x1f77fd7 14 0x139013801340223080130020a04]⟩,⟨2,269,0x1001010100120,[.raw 2 0x1f777df 18 0x1390138013402230801330224020a020308]⟩,⟨2,11736,0x110010001112,[.raw 2 0x35f7f57 10 0x1320203040135020c04]⟩,⟨2,72853,0x1110201000110,[.raw 2 0x15fdfd7 12 0x138020a0401390134013006]⟩,⟨2,50607,0x1110201001110,[.raw 2 0x15fdf57 14 0x138020a02030601390135013206]⟩,⟨2,0x21842,0x101001010021,[.raw 2 0x377ddfd 21 0x133021939192e012b012764243223320a32033211]⟩,⟨2,7228,0x210110101100,[.raw 2 0x3dd775f 8 0x131020304012f02]⟩,⟨2,18588,0x1210110101100,[.raw 2 0x1dd775f 10 0x131020c020306013302]⟩,⟨2,0x1dc27,0x110120101100,[.raw 2 0x35df75f 8 0x131020304013a02]⟩,⟨2,35039,0x101001011021,[.raw 2 0x377dd7d 18 0x13302030401390138013402240223020a0c]⟩,⟨2,6932,0x1010110021,[.raw 2 0x3f775fd 18 0x13901340133022402230a0138020a020306]⟩,⟨2,12379,0x1210111001,[.raw 2 0x3f7757d 12 0x13901340130060138020a04]⟩,⟨2,47185,0x1201001010011,[.raw 2 0x1f7ddf5 8 0x12f020131020304]⟩,⟨2,42460,0x100101111200,[.raw 2 0x37dd57f 11 0x1930012b01261907012e02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1974.length) := [(1726,0,0),(5642,0,1),(5772,0,2),(4522,0,3),(3081,0,4),(4250,0,5),(4289,0,6),(4187,0,7),(5119,0,8),(4718,0,9),(4602,0,10),(4607,0,11),(4169,0,12),(2080,1,1),(4472,1,2),(4519,1,3),(4997,1,4),(4036,1,5),(4197,1,6),(5049,1,7),(5528,1,8),(3073,1,9),(5006,1,10),(4771,1,11),(3687,1,12),(2289,2,2),(4520,2,3),(4381,2,4),(4384,2,5),(3717,2,6),(5321,2,7),(5372,2,8),(3365,2,9),(4626,2,10),(4221,2,11),(4407,2,12),(2313,3,3),(4598,3,4),(4658,3,5),(4625,3,6),(4629,3,7),(4646,3,8),(4620,3,9),(0x67c566,3,10),(4644,3,11),(4615,3,12),(0x193329,3,15),(0x4ff3e,3,16),(0x21ed5,3,20),(0x40f82,3,21),(0x59f0d,3,36),(8151,3,41),(30425,3,43),(0xa81be,3,49),(1594,4,4),(5971,4,5),(4746,4,6),(4040,4,7),(4692,4,8),(6301,4,9),(4271,4,10),(4094,4,11),(5162,4,12),(2470,5,5),(5223,5,6),(3861,5,7),(3411,5,8),(5544,5,9),(3952,5,10),(4803,5,11),(5879,5,12),(2380,6,6),(4556,6,7),(4534,6,8),(5659,6,9),(4565,6,10),(4532,6,11),(4844,6,12),(0x209d5,6,58),(2099,7,7),(4795,7,8),(4376,7,9),(4415,7,10),(5216,7,11),(4518,7,12),(1560,8,8),(4825,8,9),(4869,8,10),(4804,8,11),(4337,8,12),(1965,9,9),(4536,9,10),(5205,9,11),(4790,9,12),(1291,10,10),(5013,10,11),(6941,10,12),(0x2c9d2,10,32),(42783,10,38),(0x1b0a05,10,40),(0x4d1bb,10,44),(0x127226,10,49),(0x124296,10,51),(0x5239d4,10,52),(0x3122eb,10,55),(0x5e4bfe,10,56),(1919,11,11),(4244,11,12),(1061,12,12),(0x25e97,12,43),(0xa9835,12,56),(0x25ecc,12,58),(0x6b103,13,52),(67108,13,55),(0x3493b,28,36),(34159,28,50),(0x3b118,29,32),(0x28b3d,32,32),(0xb245e,32,36),(0x1c8bb,32,44),(0x18c94a,32,50),(0xd00fe,32,57),(0x429bc,35,35),(0x3d6002,35,36),(0x1c280,35,38),(25757,35,39),(72291,35,43),(0x153971,35,50),(0x2c50c8,35,52),(0x124f69,35,55),(0x8e00c,35,57),(0x9bd06,35,58),(0x2c3abd,36,37),(0x1e9bc,36,38),(0x93df6,36,40),(0x11d08a,36,52),(0x454cf4,36,55),(7853,38,58),(350,39,43),(0x3bece,40,50),(31984,43,44),(60004,43,55),(0x1cbc7,43,56),(0xe3a21,44,52),(0x21503,44,58),(0xe8b4f,45,50),(0x39329,45,57),(0x26151,49,56),(0x2ea6f1,50,52),(66738,50,53),(0x1e0d12,50,56),(0x3e3eb3,52,57),(0x68c7c,55,57),(0x17b416,56,57),(0x1a5c3,58,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(833,![11,-14,15,0,40,-26,-19,-11,-17,-7,-1,22,9]),(888,![11,14,-25,0,3,-40,31,7,-4,28,3,13,-21]),(245,![40,-22,-34,0,14,4,7,24,31,-36,-4,-3,3]),(1533,![20,35,33,0,-40,-40,-26,16,13,-35,2,6,-15]),(691,![13,11,-9,0,-7,-9,-11,11,-7,19,-30,-11,40]),(1006,![17,-12,-14,0,-10,-16,-14,-18,18,7,0,40,-24]),(928,![21,-5,-2,0,40,-22,17,-1,-24,-13,-7,13,5]),(246,![22,11,10,0,-17,15,-24,15,-17,-40,6,12,0]),(965,![2,40,18,0,-26,-33,8,-3,-29,24,1,6,-5]),(357,![14,-6,-11,0,11,7,-3,17,-15,16,38,-19,-40])]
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
theorem conclusion : AffineWireTree.Solves t1974 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1974

namespace W113Vega13.C04.N1976
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1976
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1976.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x2ee71,0x101001020011,[.raw 2 0x377dff5 15 0x133021938012b01263224320c190b]⟩,⟨2,0x1bcde,0x101001010021,[.raw 2 0x377ddfd 15 0x133021938012b01273224320c190b]⟩,⟨2,0x24981,0x1201001010011,[.raw 2 0x1f7ddf5 8 0x12f020131020304]⟩,⟨2,0x2ab5d,0x1110010000112,[.raw 2 0x15f7fd7 8 0x132020c04012802]⟩,⟨2,79919,0x1210110101100,[.raw 2 0x1dd775f 10 0x131020c020306013302]⟩,⟨2,13698,0x110010001112,[.raw 2 0x35f7f57 10 0x1320203040135020c04]⟩,⟨2,9779,0x1010110101120,[.raw 2 0x1dd775f 15 0x1938012b01273224320c190b013302]⟩,⟨2,0x25c6c,0x110010000112,[.raw 2 0x35f7fd7 8 0x132020128020c04]⟩,⟨2,44089,0x100101111200,[.raw 2 0x37dd57f 11 0x1930012b01261907012e02]⟩,⟨2,66953,0x1100101020110,[.raw 2 0x17ddfd7 13 0x192f012b012632241909013802]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1976.length) := [(27451,0,0),(53535,0,1),(51364,0,2),(52612,0,3),(53037,0,4),(52606,0,5),(52863,0,6),(52570,0,7),(52607,0,8),(52600,0,9),(52831,0,10),(52567,0,11),(51991,0,12),(26988,1,1),(52919,1,2),(52765,1,3),(51958,1,4),(52937,1,5),(52298,1,6),(52761,1,7),(52479,1,8),(52500,1,9),(52372,1,10),(52598,1,11),(53280,1,12),(26933,2,2),(53000,2,3),(52265,2,4),(52752,2,5),(53021,2,6),(53101,2,7),(53173,2,8),(53246,2,9),(52654,2,10),(53072,2,11),(53881,2,12),(26459,3,3),(52851,3,4),(52832,3,5),(0x13dc27,3,6),(53053,3,7),(53015,3,8),(52976,3,9),(0x4d38ee,3,10),(52758,3,11),(0x3cf64d,3,12),(0x1e44f9,3,53),(0xd60c2,3,57),(26938,4,4),(52964,4,5),(53112,4,6),(52531,4,7),(52885,4,8),(52911,4,9),(53194,4,10),(53280,4,11),(52378,4,12),(26164,5,5),(53385,5,6),(53047,5,7),(53295,5,8),(53236,5,9),(53012,5,10),(52760,5,11),(52557,5,12),(26297,6,6),(52873,6,7),(52641,6,8),(52604,6,9),(53026,6,10),(52842,6,11),(52688,6,12),(0x19af6,6,16),(0x166ee8,6,34),(0x4f181,6,50),(26665,7,7),(52924,7,8),(52933,7,9),(52958,7,10),(52628,7,11),(53013,7,12),(26381,8,8),(52715,8,9),(52962,8,10),(52860,8,11),(52925,8,12),(26339,9,9),(52925,9,10),(52857,9,11),(52885,9,12),(26591,10,10),(52876,10,11),(52409,10,12),(0x27153,10,38),(0x148ccb,10,44),(0x10f681,10,48),(0x184c61,10,49),(0xb9633,10,51),(0x449981,10,55),(26522,11,11),(52787,11,12),(26884,12,12),(0x5b379,12,13),(0xde085,12,44),(0x11db7c,12,51),(0x3bc6ad,12,55),(0xb19d1,13,53),(0x4dc01,13,57),(0x3ee6d,15,57),(0x9cb65,16,57),(0xc2047,17,36),(84876,18,25),(0x4bab0,18,36),(5744,18,43),(0x3eeb5,21,36),(0x3f448,22,36),(0x425c1,24,35),(26547,25,29),(14949,25,39),(79585,25,49),(48246,25,55),(62631,28,36),(5729,29,29),(0x289c3,29,53),(0x38ef2,29,57),(87983,32,32),(0x8ed89,32,50),(0x962ca,35,36),(38713,35,38),(6556,35,39),(0x939ec,35,55),(6359,36,38),(27050,36,39),(0x394ed0,36,49),(0x109889,36,53),(0x175853,36,55),(0xa8cab,36,56),(0x253a2e,36,57),(61939,37,43),(0xa896b,37,56),(1264,38,38),(1305,38,43),(33279,38,52),(1035,39,43),(47520,39,53),(59561,39,57),(25209,43,44),(57020,43,49),(65417,43,51),(1379,43,53),(0x1f9ee,43,55),(77255,43,57),(35639,44,53),(4139,46,50),(0x20ff9,50,52),(0xaeb98,50,55),(0x34767,50,57),(0xa5962,51,53),(0x1f8f11,51,57),(15355,52,55),(0x35799,52,56),(15807,53,54),(0x5fb99,53,56),(0x1010d0,55,56),(0x1044b0,56,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x2066b,![0,2,-2,0,-2,2,-1,-4,2,2,0,0,0]),(1697,![11,3,-14,17,-35,16,9,40,6,6,14,-25,-8]),(1475,![8,-21,10,8,0,40,-28,-2,-21,-21,0,1,8]),(1675,![24,-23,-34,1,29,7,11,-8,1,1,19,6,-40])]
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
theorem conclusion : AffineWireTree.Solves t1976 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1976

namespace W113Vega13.C04.N1978
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1978
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1978.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 27 → CachedRows.Data := ![⟨2,0x74fe643f815a72d6493a4,0x1110010000112,[.raw 2 0x15f7fd7 8 0x132020c04012802]⟩,⟨2,0x83dda32bc6513fd0564fc,0x110020000111,[.raw 2 0x35fffd5 10 0x1320201390206020306]⟩,⟨2,0x22b46baff8910895705d4,0x110010000112,[.raw 2 0x35f7fd7 8 0x132020128020c04]⟩,⟨2,0x3e55a39269de5f1875344,0x110010001112,[.raw 2 0x35f7f57 10 0x1320203040135020c04]⟩,⟨2,0x68ef9aa8f0bcd28ae5730,0x1001010100120,[.raw 2 0x1f777df 21 0x19391937012b01273223320b01330224020a020308]⟩,⟨2,0x24b4a15d29f969193faac,0x1001010101120,[.raw 2 0x1f7775f 12 0x13a02090401330224020a06]⟩,⟨2,0x692faa6ea218f69a04aa8,0x1001010000211,[.raw 2 0x1f77ff5 24 0x13702012a022903261e2166200a1e141a0a160a12029813]⟩,⟨2,0xdbf8ff1d8fdc0da98218,0x11010000211,[.raw 2 0x3d77ff5 31 0x134021e3a0a301e2f0f2d01263c240e20021f021902120e11020f060e501b]⟩,⟨2,0xc08107c5ee3059bca64e8,0x11010000112,[.raw 2 0x3d77fd7 8 0x134020130020c04]⟩,⟨2,0x6bd75b2c9db9fbf42cd2c,0x1010010201110,[.raw 2 0x1df7f57 24 0x13a020a0450355033503101290a200a1b0a1a2a1201b911]⟩,⟨2,0x4418f59a05a6a90dcf4,0x1000110101120,[.raw 2 0x1fd775f 25 0x283a1439012b2824081f021708140812021041130133020a04]⟩,⟨2,0x8ba60dfe973dc320b75ec,0x101001010021,[.raw 2 0x377ddfd 17 0x13302053a1424022002160414020d0f0d]⟩,⟨2,0x6b1d3dd8c392a9efcfd6c,0x1000010201110,[.raw 2 0x1ff7f57 32 0x13a0201af3564324b317d2f7d2e322d042b022a0b290626322001b41c04bf19]⟩,⟨2,0x18123ceadc04c2c7712c,0x10110121100,[.raw 2 0x3dd775f 13 0x1938012b012632241909012f02]⟩,⟨2,0x6a76e0f48c302a4f66ffc,0x210110101100,[.raw 2 0x3dd775f 8 0x131020304012f02]⟩,⟨2,0x21a49450aa34b6e7800fc,0x1210110101100,[.raw 2 0x1dd775f 10 0x131020c020306013302]⟩,⟨2,0xca4e0495c43a3779ea684,0x101001020011,[.raw 2 0x377dff5 23 0x13302053a0538052e142404200418020d0a0c0a0a0f13]⟩,⟨2,0xe7b6be75060bca91414c,0x1101001020011,[.raw 2 0x177dff5 13 0x12f021938012b012632241909]⟩,⟨2,0x3de97d9491c625af3ead8,0x11010101120,[.raw 2 0x3d7775f 13 0x1938012b01271907012f022404]⟩,⟨2,0x1d7dcbee93097538a5c54,0x100010201110,[.raw 2 0x37f7f57 16 0x13a013301310203080135020c020a06]⟩,⟨2,0x391faaa305ca12cf03400,0x100101111200,[.raw 2 0x37dd57f 11 0x1930012b01261907012e02]⟩,⟨2,0x1405c7dd369948466d430,0x1100101111200,[.raw 2 0x17dd57f 31 0x1e3a0a301e2f0f2d01263c240e20021f021902120e11020f060e501b013402]⟩,⟨2,0x12aaa7c4b9b16ff667f5c,0x1001120110000,[.raw 2 0x1f5f5ff 10 0x1390201320206020306]⟩,⟨2,0x57acdd2c9df98e8dc6248,0x1001120111000,[.raw 2 0x1f5f57f 10 0x1390203040132020604]⟩,⟨2,0x419a30890a01647798284,0x1000100111102,[.raw 2 0x1fdf55f 6 0x12d02012c02]⟩,⟨2,0x2a42deca0d9379b024bb8,0x110021000111,[.raw 2 0x35fdfd5 10 0x1320206040139020304]⟩,⟨2,0x73801f442a9f00085388,0x1100101020110,[.raw 2 0x17ddfd7 13 0x192f012b012632241909013802]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1978.length) := [(0x3bf2cfed6cf24457ccac4,6,43),(0x47105d556e00817b9ed688,10,23),(0x14c4c6392ab4508d93a1a8,10,24),(0x37adbd492137680b20e0b0,10,31),(0x88d4273b186200d9156bc,10,38),(0x7b3e3285000070d76518,13,13),(0x3ef2a55a155e5263571c0,13,14),(0xf5f1f7d62bb98f36265c8,13,33),(0x2332bd50988f62a362244,13,38),(0xab955cb9ee6c3b04ad6a,13,43),(0x3634822610d12b376ced8,15,32),(0xe86494572fa668d76d570,15,45),(0x2bb05dcc1542815fc5ec,17,58),(0x18ed7ed38806cba7058fc0,20,52),(0xe7c129775f41b9d734e64,20,55),(0x1b6cd26cd97bf18177894c,21,44),(0x6ff907d61b2da126d7760,22,36),(0x15f645bdb7592fbfcc7d38,22,50),(0x6cd0bfa2d6eb3800fbcd0,22,56),(0x7a5433a3c4992cd0098fc,22,57),(0x1f3da3ef08a17b6b3487f0,22,58),(0xb44fd33aeaa68d52711a0,23,23),(0xb24404b9455b8dd53510,23,38),(0x15f645bdb7592fbfcc7d38,23,56),(0x1e0d17a7e94d3dd1c0dc,25,38),(0x33fedd78438e769a423c70,26,36),(0x2ce3635e137ff028451140,26,58),(0x343f647d30778aa7c0f38,28,36),(0x530119a088a4a3a8ed044,28,58),(0x1ee05ffe279bbc5e27980,29,29),(0xa4df3f5269e75cda0e378,29,47),(0x228732bea7a279664c60c,29,55),(0x1cba7c9b478789a2b01a0,31,31),(0x7d2d475c39d25d4c03878,31,32),(0x271870ac3f793665c2324,32,38),(0x2033ab68ab559f01695650,32,49),(0x1b294791a2cbb11a14454,32,58),(0x2f94f72914d13502d5abe0,33,36),(0x16ed4058a4ceb5c4aed654,33,58),(0x4ec4b8156133d8b0d8334,36,38),(0x7b2bc1683253d97caf5f8,36,39),(0x33b73bd80b742c107eb0c,36,42),(0x24a435abedbb0f15a9a8e,36,43),(0x2dd5b64731e037f91cb1,38,43),(0x1a338158170615d020e34,38,46),(0x23ec7fedb93d2fbdc4fe8,38,52),(0x113553069bf6626408cca,38,56),(0x141f151f0ed07b7bf1756,38,57),(0xa47993de9295da4e9fa6a,38,58),(0x2323a2c9255b7f99472ec,39,53),(0x5a2e752a033f991247f2,39,55),(0x206239272d652f6fddaa4,39,58),(0xc8d309f3dea70040af0c2,40,57),(0x9ea6a9a480e99390d3dc,41,53),(0x3c803e5e39984a8fb72aa,41,55),(0x5d7b0f418c6e79509e35c,42,58),(0x1b3dac5bb4ccafb9017f,43,43),(0x1b40752a351bccaf04bec,43,51),(0xdadcf1982a21c4b8f2f7,43,55),(0xe1b91255d01d6fd1f401,43,58),(0xba464c225041179a45bf2,45,49),(0x177110028379860b59d8cc,47,47),(0x37a040499225ce3ad0c240,50,50),(0x5b3ff81ecb7a800b27532,52,52),(0x67f6f960a6417d9aed5806,53,57)]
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
theorem conclusion : AffineWireTree.Solves t1978 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1978

namespace W113Vega13.C04.N1980
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1980
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1980.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x3517e1c,0x110010000112,[.raw 2 0x35f7fd7 8 0x132020128020c04]⟩,⟨2,0x22a4180,0x110010001112,[.raw 2 0x35f7f57 10 0x1320203040135020c04]⟩,⟨2,0x4b345fe,0x1110010000112,[.raw 2 0x15f7fd7 8 0x132020c04012802]⟩,⟨2,0x5390acd,0x110020000111,[.raw 2 0x35fffd5 10 0x1320201390206020306]⟩,⟨2,0x2758b66,0x1000210100110,[.raw 2 0x1ff77d7 19 0x19391937012b012764243223320d013a020304]⟩,⟨2,0x4cb61cd,0x1002010100110,[.raw 2 0x1ff77d7 17 0x19391937012b01273223320b013a020304]⟩,⟨2,0x4e3313,0x1002010101110,[.raw 2 0x1ff7757 17 0x19391937012b012732236403320d013a02]⟩,⟨2,0x1797b52,0x210110100100,[.raw 2 0x3dd77df 8 0x13102012f020304]⟩,⟨2,0x1bf183b,0x1210110100100,[.raw 2 0x1dd77df 10 0x131020c040133020304]⟩,⟨2,0x86d8ea5,0x101001010021,[.raw 2 0x377ddfd 15 0x133021938012b01273224320c190b]⟩,⟨2,0x829214,0x101001011021,[.raw 2 0x377dd7d 21 0x1330203041939192e012b012764243223320a320f]⟩,⟨2,0x73a09b4,0x1000120111100,[.raw 2 0x1fdf55f 12 0x13b01390132040308012c02]⟩,⟨2,0x3e59706,0x1011010200110,[.raw 2 0x1d77fd7 17 0x1939192e012b01273223320a320d013002]⟩,⟨2,0x149fc3f,0x100101110200,[.raw 2 0x37dd5ff 19 0x193b193319311930012b0126320d012e020304]⟩,⟨2,0x4ef7513,0x100101111200,[.raw 2 0x37dd57f 11 0x1930012b01261907012e02]⟩,⟨2,0x1d4ce15,0x201001010011,[.raw 2 0x3f7ddf5 10 0x133020131020c020306]⟩,⟨2,0x359a562,0x1201001010011,[.raw 2 0x1f7ddf5 8 0x12f020131020304]⟩,⟨2,0xe1607,0x100101211001,[.raw 2 0x37ddd7d 17 0x130021939192e012b01273223320a320d]⟩,⟨2,0x1e54984,0x100101020110,[.raw 2 0x37ddfd7 15 0x1933012b0126322419090138020c04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1980.length) := [(0xee506,0,0),(0x1dcdaf,0,1),(0x1dd03f,0,2),(0x1dcc21,0,3),(0x1dccc2,0,4),(0x1dcdb5,0,5),(0x1dcd13,0,6),(0x1dca0e,0,7),(0x1dcafa,0,8),(0x1dcafa,0,9),(0x1dcce3,0,10),(0x1dce64,0,11),(0x1dcc22,0,12),(0xee4a6,1,1),(0x1dcbde,1,2),(0x1dcc82,1,3),(0x1dcf5b,1,4),(0x1dcf34,1,5),(0x1dcbd2,1,6),(0x1dcc2d,1,7),(0x1dcbd3,1,8),(0x1dcb7b,1,9),(0x1dcdfe,1,10),(0x1dcc93,1,11),(0x1dcb03,1,12),(0xee4f6,2,2),(0x1dcc87,2,3),(0x1dd04c,2,4),(0x1dca58,2,5),(0x1dcc0b,2,6),(0x1dcbfb,2,7),(0x1dcd7d,2,8),(0x1dcd6d,2,9),(0x1dca8d,2,10),(0x1dcbce,2,11),(0x1dcd3b,2,12),(0xee68c,3,3),(0x1dcbee,3,4),(0x1dccfb,3,5),(0x1dccf4,3,6),(0x1dcd1c,3,7),(0x1dccee,3,8),(0x1dcd06,3,9),(0x1dcd16,3,10),(0x1dcd00,3,11),(0x1dcd0d,3,12),(0x300cd221,3,15),(0x1914b265,3,16),(0x1137687e,3,20),(0x1d35f63,3,21),(0x2423757e,3,25),(0x5008b67,3,30),(0x14c2fd3,3,39),(0x58d3480c,3,49),(0xc1228b52,3,59),(0xee792,4,4),(0x1dc942,4,5),(0x1dcc4d,4,6),(0x1dc7a8,4,7),(0x1dca77,4,8),(0x1dca8e,4,9),(0x1dcbf5,4,10),(0x1dd0b8,4,11),(0x1dcc58,4,12),(0xee588,5,5),(0x1dccfd,5,6),(0x1dcffd,5,7),(0x1dcf74,5,8),(0x1dcf7c,5,9),(0x1dca85,5,10),(0x1dc94a,5,11),(0x1dcebe,5,12),(0xee541,6,6),(0x1dce3d,6,7),(0x1dcd79,6,8),(0x1dcd6a,6,9),(0x1dcd88,6,10),(0x1dcbf9,6,11),(0x1dccaf,6,12),(0xee94d,7,7),(0x1dce96,7,8),(0x1dce9c,7,9),(0x1dcd15,7,10),(0x1dc816,7,11),(0x1dcd60,7,12),(0xee5f2,8,8),(0x1dcc0b,8,9),(0x1dcf63,8,10),(0x1dccb0,8,11),(0x1dcb74,8,12),(0xee60e,9,9),(0x1dcf66,9,10),(0x1dccb5,9,11),(0x1dcb6d,9,12),(0xee487,10,10),(0x1dcb5f,10,11),(0x1dcfd9,10,12),(0xc06c7e,10,39),(0x30b968b1,10,44),(0x20b3635c,10,48),(0x27394652,10,49),(0x68ab5e5a,10,55),(0xee86d,11,11),(0x1dce2a,11,12),(0xee596,12,12),(0xcd80d229,12,35),(0x16674a8,12,43),(0x85de5dd,12,44),(0xc6677a2,12,52),(0xb3d89ae7,12,55),(0x2a05845,13,32),(0x10073d1e,13,59),(0x260d2bad,14,36),(0x99f79d,14,43),(0x1fb40e9f,17,36),(0x30cade,18,43),(0x1d46aaa5,22,36),(0x68ba43e,23,35),(0x15748df3,32,36),(0x1c623fd,32,43),(0x452d1f8,32,51),(0x6384cb0,32,59),(0x7fc6067a,35,36),(0xeaccd48,35,37),(0x262f093,35,38),(0x324a90ec,35,49),(0xf44c485b,35,55),(0x8eba656,35,56),(0x2b13a45b,35,58),(0x250b4b17,35,59),(0x167185c,36,38),(0x17b4e0b,36,39),(0x2883430,36,43),(0x4d398d86,36,45),(0x97d7fb7e,36,49),(0x228b3db3,36,55),(0x978ff77a,36,59),(0x69949c,38,59),(0x21ccb0,39,43),(0x3421c18,39,46),(0x14ebd7e,39,50),(0x133afde,39,52),(0x116a079,39,59),(0xc14b54,43,50),(0x489ed71,43,55),(0x27e7eb,43,58),(0x14fab192,44,59),(0xce44b41,45,57),(0x2c1652d4,50,50),(0x1b155401,50,55),(0x2e8fa831,50,59),(0x1fdee6a0,51,59),(0x40a451ab,52,57),(0x7217a08,55,57),(0x93c2e85,56,56),(0x865c015b,57,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x15c7d6b,![0,1,-1,0,1,1,-3,-4,1,1,0,1,0]),(0x87227,![5,-6,18,0,31,-40,9,-11,-13,-13,-5,25,1]),(0x124b3a,![10,-12,-40,0,20,4,31,-9,12,12,0,3,-2]),(0x1cb99f,![40,23,-20,0,-5,-38,-22,20,11,11,-1,-12,-3]),(0x17053b,![10,-2,1,0,31,-14,-5,-40,-9,-9,-3,33,2]),(0x5d675,![4,-24,-13,0,18,17,-40,-1,12,12,-1,-13,4]),(0x1567c9,![7,17,-15,0,2,-28,5,-5,21,21,-40,-13,28])]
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
theorem conclusion : AffineWireTree.Solves t1980 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1980

namespace W113Vega13.C04.N1982
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1982
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1982.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x1aa5f,0x1110010000112,[.raw 2 0x15f7fd7 8 0x132020c04012802]⟩,⟨2,0x20c3b,0x110010000112,[.raw 2 0x35f7fd7 8 0x132020128020c04]⟩,⟨2,48512,0x110020000111,[.raw 2 0x35fffd5 12 0x13202013c01390133020308]⟩,⟨2,38005,0x1010110101120,[.raw 2 0x1dd775f 29 0xf3c0a3b05390a380536012b28240a23041404101e0c0a0a2819013302]⟩,⟨2,18632,0x1010110121100,[.raw 2 0x1dd775f 15 0x1938012b01263224320c190b013302]⟩,⟨2,0x1d10b,0x1210110101100,[.raw 2 0x1dd775f 10 0x131020c020306013302]⟩,⟨2,0x1d314,0x1001010100120,[.raw 2 0x1f777df 21 0x19391937012b01273223320b01330224020a020308]⟩,⟨2,93192,0x1002010100110,[.raw 2 0x1ff77d7 17 0x19391937012b01273223320b013a020304]⟩,⟨2,19630,0x1002010101110,[.raw 2 0x1ff7757 17 0x19391937012b012732236403320d013a02]⟩,⟨2,66416,0x201001010011,[.raw 2 0x3f7ddf5 10 0x133020131020c020306]⟩,⟨2,96258,0x1201001010011,[.raw 2 0x1f7ddf5 8 0x12f020131020304]⟩,⟨2,42053,0x1101001010021,[.raw 2 0x177ddfd 13 0x12f021938012b012732241909]⟩,⟨2,79411,0x100101111200,[.raw 2 0x37dd57f 11 0x1930012b01261907012e02]⟩,⟨2,15915,0x100101020110,[.raw 2 0x37ddfd7 15 0x1933012b0126322419090138020c04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1982.length) := [(9371,0,0),(18613,0,1),(18410,0,2),(18665,0,3),(18609,0,4),(18667,0,5),(18654,0,6),(18665,0,7),(18655,0,8),(18666,0,9),(18673,0,10),(18642,0,11),(18648,0,12),(8764,1,1),(18127,1,2),(18871,1,3),(19040,1,4),(18928,1,5),(18741,1,6),(18864,1,7),(18782,1,8),(18903,1,9),(18786,1,10),(18925,1,11),(18943,1,12),(9337,2,2),(18726,2,3),(18947,2,4),(18662,2,5),(18760,2,6),(18695,2,7),(18710,2,8),(18772,2,9),(18679,2,10),(18660,2,11),(18762,2,12),(0x353c1b,3,3),(18506,3,4),(18570,3,5),(18581,3,6),(18577,3,7),(18580,3,8),(18543,3,9),(18601,3,10),(18568,3,11),(0x7ab5d0,3,12),(0x4d9e4,3,13),(13179,3,16),(0x188e1c,3,32),(0x41b3cc,3,35),(0x230df8,3,36),(47324,3,39),(14902,3,43),(0x16e370,3,47),(0x15171c,3,59),(9224,4,4),(18561,4,5),(18475,4,6),(18502,4,7),(18491,4,8),(18483,4,9),(18454,4,10),(18545,4,11),(18527,4,12),(9239,5,5),(18720,5,6),(18554,5,7),(18644,5,8),(18629,5,9),(18639,5,10),(18488,5,11),(18529,5,12),(9207,6,6),(18601,6,7),(18518,6,8),(18484,6,9),(18521,6,10),(18694,6,11),(18542,6,12),(9300,7,7),(18598,7,8),(18561,7,9),(18628,7,10),(18575,7,11),(18559,7,12),(9279,8,8),(18507,8,9),(18583,8,10),(18646,8,11),(18555,8,12),(9262,9,9),(18523,9,10),(18584,9,11),(18578,9,12),(9310,10,10),(18637,10,11),(18589,10,12),(0x1ab5f,10,38),(46854,10,39),(0x10ea7c,10,48),(0x23c73d,10,51),(0x6fbdd,10,55),(9253,11,11),(18538,11,12),(9287,12,12),(0xaf680,12,32),(0xf6c6e,12,36),(45230,12,43),(0x15e6ac,12,45),(0x293d6c,12,50),(0x4f068b,12,55),(0x2d3ce,13,32),(0xa496a,13,55),(87633,15,60),(0x40764,16,60),(0x2050e,18,36),(11826,18,43),(0x7869c,24,35),(0x59a45,24,60),(0x7d45e,25,60),(0x258e5,32,35),(0x1bcb42,32,36),(58070,32,43),(0xeeb10,32,50),(32593,32,56),(0x11d55b,35,45),(0x1748e8,35,49),(0x3ac1bd,35,55),(62307,35,56),(0x656d6,35,60),(0x218ef,36,43),(0x1c3daa,36,45),(0x53ccf,36,46),(0x52a1e0,36,55),(0x1be2bd,36,58),(0x4e66cd,36,59),(0x3126e3,36,60),(1447,38,43),(1826,38,52),(16965,38,56),(1229,39,43),(0x67848,40,59),(35706,43,49),(31205,43,50),(0x37289,43,55),(29935,43,59),(25696,43,60),(0x14c6e5,45,57),(0x7ef15,45,59),(0x27c50,45,60),(0xe60e9,46,59),(0xcb785,49,60),(0x458c6,50,50),(0x4a28d,50,56),(0x5ad67,50,60),(0x54cb5,52,57),(0x138edf,52,59),(0x62efe,55,56),(93354,55,57),(0x10d6d0,55,59),(0x9b332,55,60),(0x65eec,56,59),(0xfb711,56,60),(0x85f42,60,60)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(65513,![0,2,-2,0,-4,2,0,-2,2,1,0,0,0]),(864,![2,-20,14,0,-13,29,-40,4,-20,-23,-14,28,0])]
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
theorem conclusion : AffineWireTree.Solves t1982 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1982

namespace W113Vega13.C04.N1984
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1984
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1984.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0x20f6b01a1f020f509d9880,0x110010000112,[.raw 2 0x35f7fd7 8 0x132020128020c04]⟩,⟨2,0x5b179f49f70b1ce9d0735c,0x1110010000112,[.raw 2 0x15f7fd7 8 0x132020c04012802]⟩,⟨2,0x58229dc363f5132954c2b8,0x110020000111,[.raw 2 0x35fffd5 10 0x1320201390206020306]⟩,⟨2,0x288e914835598ecad8fa90,0x110101001120,[.raw 2 0x35ddf5f 24 0x13d023c3c1e391e381e2e1e2d01290a1a3019181001af13]⟩,⟨2,0x214e647879101c17c85f10,0x110201001110,[.raw 2 0x35fdf57 32 0x13d020a3c143b193a7d3919384b370f351e3223315f2d04292017061201ff1b]⟩,⟨2,0x2c7a4aff655bdb8b30cc6c,0x110210001110,[.raw 2 0x35f7f57 15 0x193b012b0126322419090135020c04]⟩,⟨2,0x79deae7d74e5ca58c09fc,0x1110210001110,[.raw 2 0x15f7f57 15 0x193b012b01263224320c190b013502]⟩,⟨2,0x7e9e31f47fa0bf5a24888,0x1001010100120,[.raw 2 0x1f777df 21 0x19391937012b01273223320b013d0138012f022408]⟩,⟨2,0x1b68b8441979b24c9a774,0x10110100120,[.raw 2 0x3dd77df 16 0x13d01390134022402230a012f020304]⟩,⟨2,0x2df37582b432d7c64a5170,0x1101001020011,[.raw 2 0x177dff5 13 0x12f021938012b012632241909]⟩,⟨2,0x3f69438bea7c10ab2c63e4,0x1001010110021,[.raw 2 0x1f775fd 24 0x3c3c1e391e381e2e1e2d01290a1a3019181001af13013d02]⟩,⟨2,0x29e2471c0df1d9ae3a0574,0x10110121100,[.raw 2 0x3dd775f 13 0x1938012b012632241909012f02]⟩,⟨2,0x2338effac91b3555b0b2b4,0x1011010200110,[.raw 2 0x1d77fd7 17 0x1939192e012b01273223320a320d013002]⟩,⟨2,0x27503f8a4db1a45d15272c,0x111001010021,[.raw 2 0x357ddfd 21 0x133020a0419391937012b0127642432236403320f]⟩,⟨2,0x6589d8769500b442905a4,0x100101111200,[.raw 2 0x37dd57f 11 0x1930012b01261907012e02]⟩,⟨2,0x45851a5f3672faa2efdf50,0x110100111200,[.raw 2 0x35df57f 23 0xf3c053b05310a2d0c200414040f0a0a23110137020604]⟩,⟨2,0x224daca45453bcd6804444,0x1100101111200,[.raw 2 0x17dd57f 13 0x1930012b0126320c1909013402]⟩,⟨2,0x4e440f9e7140f7c6af824,0x1010110201,[.raw 2 0x3f775fd 21 0x53c05380f3705310620021902170a0f013d020c04]⟩,⟨2,0x2b899aebe711a631799378,0x201001010011,[.raw 2 0x3f7ddf5 10 0x133020131020c020306]⟩,⟨2,0x225d7d1a1d3f1a2ab84360,0x100101020110,[.raw 2 0x37ddfd7 15 0x1933012b0126322419090138020c04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1984.length) := [(0xc841f83ad2d09eb8492db0,3,15),(0x890eaded9886ca214d8440,3,16),(0x31d27f372ca486795a1924,6,39),(0x3ebaf75785b1f8f5b58d08,10,23),(0x1f480b028bff7163e705688,10,31),(0x33aae3a211462177d2c568,10,38),(0x5cec8a11fd74ab9ac0a38,10,39),(0xce85f6224b6b617c669228,12,18),(0x809563faef26f36175297c,12,43),(0x139287b8706cdceeddcbe0,13,22),(0x111263f8bf7ec8b60360,13,32),(0x6888610d282128b48be6a8,13,35),(0x49d076bfb1b6a02fcf2398,14,36),(0x149fc57835f77656e313a4,14,60),(0x64d17caaa969f1cbadcb08,15,32),(0x4da8293fb22d283a28af0,15,35),(0x89001b8383bd77095a8d24,15,45),(0x531d82d2d34d2fcf442088,15,50),(0x599d3138b74f1ffa67be58,15,55),(0x4b8fa2548551195fe7b618,16,32),(0xd2e689ced601c9de5baf44,16,55),(0x1115753e6d7bd03df8f7778,17,36),(0xaf59cc1c76d5298055e00,18,36),(0xb68fc0c1af9663b26af714,18,60),(0xa07f776c72606730e31868,20,55),(0x1a67744d0ca0f0462a2c28,21,25),(0x10d8191c67521d3b84dc8c0,21,36),(0xbf21d87c4e78a09e2b5bb0,21,57),(0x844c98ddf3f4ee08dca434,22,59),(0x46baaca068c3a7ca7bafb0,23,56),(0x172c264d41fd82e1509bf0,24,56),(0xed03d1a7e017cef1e2db78,25,35),(0x132dc393742242d29c046c,25,52),(0x5412c3abd088d028abfaa4,25,53),(0x453b47b1eb2821ac3dc588,28,60),(0x3488292ddcae6adb9eac48,29,60),(0x60b71e1575ed9fdc1b9fb0,29,61),(0x11e7bfae3277ee291ec408,31,36),(0xbb4868d962407e6a3f940,31,50),(0x11d77ee4f32cb846475dbbc,31,61),(0x59a940de1b3e2059309cc,32,38),(0x4159a269b314a36140d92c,32,57),(0x1594d6753dd9a84125590bc,32,60),(0x1bcdd80f812eb91154144c,33,50),(0x1698176f408f520aa54fe0,33,59),(0x4f3617f567442dc767c9dc,33,60),(0x2651d15dfc31d39de1f00,35,41),(0x31b9cd31ee5cbe2b541f72,35,43),(0x1a41963301a39ceeb1faf8,36,38),(0x1f32c8a95d29d4ed0d838,38,43),(0x10a87fe1858b7e713691f4,38,56),(0x13384b141e9aebd5797e6,38,57),(0x244c0be0b8a2423694a41,39,43),(0x5ea3706c856bef8b35caa,39,52),(0x816dfa341a55991395fe4,39,56),(0x4aa1b66c9c6ff722e7376,39,61),(0x2b0c25b56a99bea8a181a,41,55),(0x1575b3825407a581d450e2,42,61),(0xc87a0a8cde042c3b403d,43,43),(0x99ffc4bdd43dd17c66f18,43,49),(0x26daf3a4bee6bedebde084,43,50),(0x19599d594d13d8fec4d05,43,55),(0x44311fb8f1592053904ff,43,57),(0x25eea3691404770c2f41b4,43,60),(0xea4f10bd8ad964067b544a,46,59),(0x1fb6cceb9492b4272ea9442,47,60),(0xf7b4f4887c10e4a94f9f62,49,56),(0x206b16cec38f291e243aa14,50,50),(0x706f5ccb850dbfc2a4be2,53,57),(0x406bc0be13dddeefdae680,56,57),(0x19b3fcd596a7952609d028,56,59),(0x1bf6593cc0914701ec0062,58,60)]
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
theorem conclusion : AffineWireTree.Solves t1984 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1984

namespace W113Vega13.C04.N1985
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1985
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1985.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 23 → CachedRows.Data := ![⟨2,0x9d7dfe1,0x110010000112,[.raw 2 0x35f7fd7 8 0x132020128020c04]⟩,⟨2,0x35e845f,0x110020000111,[.raw 2 0x35fffd5 10 0x1320201390206020306]⟩,⟨2,0x258c31f,0x110210001110,[.raw 2 0x35f7f57 15 0x193b012b0126322419090135020c04]⟩,⟨2,0x66ee5c9,0x1001010100120,[.raw 2 0x1f777df 17 0x193d012b0127190701330224020a020308]⟩,⟨2,0xbfac4f,0x1001010101120,[.raw 2 0x1f7775f 17 0x193d012b01273203190901330224020a06]⟩,⟨2,0x137c962,0x1001020111001,[.raw 2 0x1f7f57d 15 0x13d020304192c012b012632241909]⟩,⟨2,0x1bf217e,0x1001011000211,[.raw 2 0x1f75ff5 23 0x1370206040f3c053b05310a2d0c200414040f0a0a2311]⟩,⟨2,72895,0x1001020110001,[.raw 2 0x1f7f5fd 15 0x13d02192c012b012632243203190b]⟩,⟨2,0x4b055b2,0x101001010021,[.raw 2 0x377ddfd 15 0x133021938012b01273224320c190b]⟩,⟨2,0x98217e,0x1010110121100,[.raw 2 0x1dd775f 15 0x1938012b01263224320c190b013302]⟩,⟨2,0x558dce5,0x110101021110,[.raw 2 0x35ddf57 28 0x193b19360c2b072602ac2414213c20321d3c0d03f40302c515013d02]⟩,⟨2,0x1af8739,0x1010110120100,[.raw 2 0x1dd77df 17 0x193d012b01263224320a190b0133020304]⟩,⟨2,0x98257a,0x1000120111100,[.raw 2 0x1fdf55f 15 0x193d012b012632243203190b012c02]⟩,⟨2,0x2df449c,0x1000110121100,[.raw 2 0x1fd775f 17 0x193d012b012632243203190b0133020a04]⟩,⟨2,0x129b74e,0x1011010200110,[.raw 2 0x1d77fd7 17 0x1939192e012b01273223320a320d013002]⟩,⟨2,0x705e51,0x110101020110,[.raw 2 0x35ddfd7 25 0xd2b0129072602ac240a213c203c1d3c0d02c511013d020304]⟩,⟨2,0x3b7a456,0x100101111200,[.raw 2 0x37dd57f 11 0x1930012b01261907012e02]⟩,⟨2,0x57bddbd,0x110100111200,[.raw 2 0x35df57f 23 0xf3c053b05310a2d0c200414040f0a0a23110137020604]⟩,⟨2,0x12e34e8,0x1100101111200,[.raw 2 0x17dd57f 13 0x1930012b0126320c1909013402]⟩,⟨2,0x1565e1,0x1001010210001,[.raw 2 0x1f77dfd 13 0x13d021930012b0127320a1909]⟩,⟨2,0x14efd4d,0x201001010011,[.raw 2 0x3f7ddf5 10 0x133020131020c020306]⟩,⟨2,0xc386e,0x201001011011,[.raw 2 0x3f7dd75 10 0x1330203040131020c04]⟩,⟨2,0x4b05b51,0x1201001010011,[.raw 2 0x1f7ddf5 8 0x12f020131020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1985.length) := [(0xc4a0b,0,0),(0x188bb3,0,1),(0x1885d4,0,2),(0x188baa,0,3),(0x188bb0,0,4),(0x18872e,0,5),(0x188add,0,6),(0x188f3a,0,7),(0x188b36,0,8),(0x188b49,0,9),(0x188c3c,0,10),(0x188daf,0,11),(0x188bcc,0,12),(0x311b053a,0,36),(0xc47d8,1,1),(0x188aad,1,2),(0x188bd5,1,3),(0x1889a9,1,4),(0x188a75,1,5),(0x188c4e,1,6),(0x1888a1,1,7),(0x188c69,1,8),(0x188c32,1,9),(0x188bdd,1,10),(0x188db4,1,11),(0x188ba2,1,12),(0xc4aa4,2,2),(0x188bdf,2,3),(0x188eb2,2,4),(0x188d50,2,5),(0x188c09,2,6),(0x1886e8,2,7),(0x18885f,2,8),(0x1887e2,2,9),(0x188aca,2,10),(0x188d23,2,11),(0x188b8b,2,12),(0xc45d0,3,3),(0x188b83,3,4),(0x188ba9,3,5),(0x188b7d,3,6),(0x188b99,3,7),(0x188b82,3,8),(0x188b90,3,9),(0x188b91,3,10),(0x188b84,3,11),(0x188ba2,3,12),(0x75fff02,3,14),(0x4e2a2bd9,3,15),(0xeca6544,3,16),(0x1b431aa8,3,32),(0x14b3f634,3,37),(0x19e25782,3,49),(0x11f5501b,3,59),(0xc47e7,4,4),(0x1888b0,4,5),(0x188aa1,4,6),(0x188884,4,7),(0x1889a9,4,8),(0x1889ca,4,9),(0x188c33,4,10),(0x188f8b,4,11),(0x188ba4,4,12),(0xc4804,5,5),(0x188a5d,5,6),(0x188e8a,5,7),(0x188c71,5,8),(0x188c86,5,9),(0x188ae1,5,10),(0x188887,5,11),(0x188b9f,5,12),(0xc4695,6,6),(0x1889d9,6,7),(0x188c50,6,8),(0x188ca3,6,9),(0x5a982903,6,10),(0x188d8a,6,11),(0x188ba7,6,12),(0x5631457,6,39),(0xc4b32,7,7),(0x188d2c,7,8),(0x188d51,7,9),(0x188b22,7,10),(0x1884c9,7,11),(0x188bd1,7,12),(0xc472e,8,8),(0x188e74,8,9),(0x188c69,8,10),(0x188952,8,11),(0x188ba2,8,12),(0xc475c,9,9),(0x188c1d,9,10),(0x18895d,9,11),(0x188bd6,9,12),(0xc4681,10,10),(0x188b6d,10,11),(0x188b7e,10,12),(0x139f7f09,10,31),(0x1e350e9,10,39),(0x143470d3,10,44),(0xbca32a6c,10,55),(0xc4845,11,11),(0x188bae,11,12),(0xc45e2,12,12),(0x1d1ea121,12,16),(0x152599c0,12,22),(0x319e95cd,12,36),(0x6957719,12,43),(0x1ec59b6,12,45),(0x4cd6cca3,12,55),(0x41fe024,12,57),(0x50a2d1d,12,59),(0x9c329404,12,60),(0xc1fec62,13,32),(0x14377831,13,55),(0x3eb02d4a,14,36),(0x4fa91f,18,43),(0x7d11ab2,21,36),(0xf6a1830,22,36),(0x1003800,31,36),(0x96d2d587,32,36),(0x59796,32,39),(0x48c3bbe,32,43),(0x16d56824,32,57),(0x377e017b,32,59),(0x2a33768,35,38),(0x32676a1,35,39),(0x1618a81,35,40),(0x63fb28b1,35,55),(0x9c36b6f,36,37),(0x8110fd0,36,38),(0x1ec81fe4,36,45),(0x87c66b2b,36,46),(0x4f8a2852,36,49),(0xb93bc9,36,56),(0x1d4152,39,43),(0x3d203cf,39,46),(0x17bcabf,39,52),(0x2990264,43,49),(0x381462f,43,50),(0x3c39dd9,43,55),(0x1760b6b,43,59),(0x610ed11,45,57),(0x4da2c30b,46,59),(0x1263c2b4,55,57),(0xfc56c64,58,59),(0x2953ec1,60,60)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x13cbe6,![5,27,-18,0,6,-40,21,-31,18,18,12,20,0]),(0x4b919,![29,-24,24,0,33,-40,-13,8,-25,-25,7,27,0]),(0xf5eaf,![26,16,-4,0,-1,-26,6,-22,-13,-13,10,40,0]),(0x657ca,![5,-13,9,0,-5,3,-40,6,-5,-5,18,7,0]),(0x1b7d1,![4,0,-19,0,35,14,-31,-34,-1,-1,-40,0,0]),(0x4a3da,![19,-14,-40,0,5,7,4,10,9,9,15,1,0]),(0x250d8b,![29,40,-12,0,-27,-18,-23,29,1,1,-28,-22,0]),(0x9955f,![9,-1,12,0,-13,-40,-2,9,-6,-6,28,39,0]),(0x5223c04,![1,3,-4,0,2,-2,4,-4,1,1,-1,2,0]),(0x32ead,![26,-17,-40,0,-6,-1,2,32,13,13,12,-9,0]),(0x23676b,![17,40,2,0,-19,-20,-16,13,-1,-1,-27,-16,0])]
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
theorem conclusion : AffineWireTree.Solves t1985 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1985

namespace W113Vega13.C04.N1987
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1987
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1987.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 7 → CachedRows.Data := ![⟨2,20607,0x210110101100,[.raw 2 0x3dd775f 8 0x131020304012f02]⟩,⟨2,82804,0x1110010001112,[.raw 2 0x15f7f57 10 0x132020c020306013502]⟩,⟨2,0x248f6,0x1110010000112,[.raw 2 0x15f7fd7 8 0x132020c04012802]⟩,⟨2,0x5714a,0x201001010011,[.raw 2 0x3f7ddf5 10 0x133020131020c020306]⟩,⟨2,87491,0x1201001010011,[.raw 2 0x1f7ddf5 8 0x12f020131020304]⟩,⟨2,0x47d0e,0x110010000112,[.raw 2 0x35f7fd7 8 0x132020128020c04]⟩,⟨2,8508,0x100101111200,[.raw 2 0x37dd57f 11 0x1930012b01261907012e02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1987.length) := [(5306,0,0),(11814,0,1),(12246,0,2),(10701,0,3),(11346,0,4),(11268,0,5),(10109,0,6),(10209,0,7),(11046,0,8),(11382,0,9),(10692,0,10),(11448,0,11),(11149,0,12),(6483,1,1),(10418,1,2),(10401,1,3),(11078,1,4),(10387,1,5),(12087,1,6),(9025,1,7),(11793,1,8),(12636,1,9),(9892,1,10),(11070,1,11),(11027,1,12),(5491,2,2),(11185,2,3),(10923,2,4),(12100,2,5),(11583,2,6),(13052,2,7),(10285,2,8),(9041,2,9),(11223,2,10),(10827,2,11),(11049,2,12),(5652,3,3),(11545,3,4),(11369,3,5),(0x511978,3,6),(12075,3,7),(11025,3,8),(11190,3,9),(11752,3,10),(11281,3,11),(11292,3,12),(0x28db9,3,21),(0x264969,3,35),(0x3eb47,3,37),(23463,3,39),(18976,3,43),(0xa88aa,3,52),(0x172c4d,3,55),(0x10d158,3,56),(5348,4,4),(11414,4,5),(11877,4,6),(12629,4,7),(11093,4,8),(10606,4,9),(11761,4,10),(10615,4,11),(11141,4,12),(6202,5,5),(9059,5,6),(10783,5,7),(10826,5,8),(10329,5,9),(11290,5,10),(11764,5,11),(11289,5,12),(5763,6,6),(9480,6,7),(12602,6,8),(12980,6,9),(10743,6,10),(11321,6,11),(11288,6,12),(5775,7,7),(9794,7,8),(10443,7,9),(12526,7,10),(12626,7,11),(11280,7,12),(0x57c8fe,7,46),(5145,8,8),(13419,8,9),(11420,8,10),(12204,8,11),(11289,8,12),(6846,9,9),(10975,9,10),(10127,9,11),(11293,9,12),(6119,10,10),(11008,10,11),(11281,10,12),(67073,10,38),(5097,11,11),(11277,11,12),(5641,12,12),(67976,12,13),(0x50a4a,12,15),(0x7b6ba,12,16),(0xcc7e3,12,25),(0x1f1cc4,12,36),(0x8e81c,12,49),(0x253520,12,50),(10745,13,38),(12277,13,39),(0x22db9,13,45),(0x5c100,13,46),(0x11d63a,13,53),(0xce256,13,56),(0xe951e,16,56),(0x32e36,18,36),(4762,18,43),(0x4fead,18,55),(29134,20,23),(12222,20,25),(50435,20,44),(6412,20,56),(16564,22,25),(0x11d030,22,36),(18649,22,52),(27567,23,35),(7038,23,43),(0x11c605,23,55),(94403,24,25),(0x23ea0,24,36),(0x9cddf,24,46),(0x2da06,24,56),(32648,25,39),(0x2314f,25,53),(78277,26,52),(26348,28,52),(0x50bd0,29,56),(0x1ab7f,30,52),(0xb24d2,32,50),(0xe0583,34,36),(0xe4df8,34,53),(0x18ffcb,35,52),(0x5c85d,36,37),(67572,36,39),(0x12be0e,36,49),(0xb3ad6,36,53),(42440,37,43),(3564,38,43),(71518,38,55),(301,39,43),(5598,39,51),(29011,39,52),(6011,39,56),(16445,43,46),(0x21de3,43,49),(99907,43,56),(0x3fa7f,44,45),(0xd3869,44,52),(0x123c23,44,53),(0x9e157,44,55),(0x121825,46,50),(0x9aee9,46,51),(0x275f00,49,55),(0x7bd0e,50,53),(0xaf922,50,55),(0x6493b,50,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(5265,![2,3,-3,0,-3,2,-3,-4,3,3,0,1,0]),(46,![20,-2,-34,-6,-24,37,28,40,-12,-12,3,-14,0]),(3671,![2,22,-12,-6,-1,-4,6,-40,1,33,-4,5,0]),(423,![31,12,-34,19,-28,4,17,14,40,-3,1,-30,0]),(936,![26,10,-21,-5,-23,40,-9,-4,2,-4,-10,-7,0]),(341,![3,34,-25,-2,-11,-28,33,-24,35,40,-14,-13,0]),(459,![6,-28,-34,22,9,6,3,28,11,25,40,-12,0]),(1482,![10,-1,-6,8,-3,4,11,-29,-40,22,14,30,0])]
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
theorem conclusion : AffineWireTree.Solves t1987 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1987

namespace W113Vega13.C04.N1991
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1991
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1991.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,38017,0x110010000112,[.raw 2 0x35f7fd7 8 0x132020128020c04]⟩,⟨2,31893,0x1110010000112,[.raw 2 0x15f7fd7 8 0x132020c04012802]⟩,⟨2,0x3f977,0x110020000111,[.raw 2 0x35fffd5 10 0x1320201380206020306]⟩,⟨2,42509,0x210010000111,[.raw 2 0x3df7fd5 19 0x13202323a19381937012b012732236403320f]⟩,⟨2,48733,0x1201101111000,[.raw 2 0x1f5d57f 19 0x323a19381937012b012732236403320f013202]⟩,⟨2,63736,0x12010100110,[.raw 2 0x3df77d7 19 0x193819373234012b01273223320d013a020304]⟩,⟨2,42852,0x101001010021,[.raw 2 0x377ddfd 21 0x1330219381937322e012b01276424322364033211]⟩,⟨2,17298,0x210110101100,[.raw 2 0x3dd775f 8 0x131020304012f02]⟩,⟨2,30325,0x100101011201,[.raw 2 0x37ddd7d 23 0x13b013a013204030819381937322e012b01273223320d]⟩,⟨2,88539,0x10110101120,[.raw 2 0x3dd775f 21 0x193819373234012b01276424322364033211012f02]⟩,⟨2,38836,0x1010110101120,[.raw 2 0x1dd775f 21 0x19381937322e012b01276424322364033211013302]⟩,⟨2,61775,0x1000120111100,[.raw 2 0x1fdf55f 14 0x13b01380132020c04030a012c02]⟩,⟨2,36777,0x100101111200,[.raw 2 0x37dd57f 11 0x1930012b01261907012e02]⟩,⟨2,64116,0x100101211001,[.raw 2 0x37ddd7d 17 0x1300219381937322e012b01273223320d]⟩,⟨2,1398,0x1100101211001,[.raw 2 0x17ddd7d 19 0x130020c04193819373234012b01273223320d]⟩,⟨2,77636,0x201001010011,[.raw 2 0x3f7ddf5 10 0x133020131020c020306]⟩,⟨2,55089,0x1201001010011,[.raw 2 0x1f7ddf5 8 0x12f020131020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1991.length) := [(7884,0,0),(13708,0,1),(13586,0,2),(14956,0,3),(15542,0,4),(13977,0,5),(15538,0,6),(14618,0,7),(14736,0,8),(14782,0,9),(14931,0,10),(15380,0,11),(14918,0,12),(7039,1,1),(14580,1,2),(15102,1,3),(14272,1,4),(15069,1,5),(15230,1,6),(15080,1,7),(15018,1,8),(15094,1,9),(15149,1,10),(15384,1,11),(15151,1,12),(7437,2,2),(14911,2,3),(14084,2,4),(15537,2,5),(14978,2,6),(15312,2,7),(15172,2,8),(15142,2,9),(14953,2,10),(14246,2,11),(14982,2,12),(0x40286d,3,3),(14754,3,4),(14528,3,5),(14516,3,6),(14502,3,7),(14553,3,8),(14505,3,9),(14540,3,10),(14493,3,11),(14512,3,12),(0xd79a8,3,20),(0x10cf74,3,22),(0x91123,3,25),(0x6eed3d,3,35),(0x11c66b3,3,36),(0x2a46c,3,38),(0x22f50,3,43),(0x4b975d,3,52),(0x1e579b,3,55),(0x67d4e3,3,56),(0x16ab04,3,59),(7656,4,4),(14315,4,5),(15138,4,6),(14714,4,7),(14759,4,8),(14717,4,9),(14749,4,10),(14574,4,11),(14747,4,12),(7459,5,5),(13487,5,6),(14421,5,7),(14454,5,8),(14416,5,9),(14488,5,10),(14985,5,11),(14511,5,12),(7681,6,6),(14220,6,7),(14317,6,8),(14375,6,9),(14543,6,10),(14892,6,11),(14528,6,12),(7229,7,7),(14460,7,8),(14454,7,9),(14497,7,10),(14666,7,11),(14498,7,12),(7269,8,8),(14484,8,9),(14549,8,10),(14607,8,11),(14524,8,12),(7219,9,9),(14523,9,10),(14673,9,11),(14468,9,12),(7247,10,10),(14499,10,11),(14477,10,12),(7011,11,11),(14494,11,12),(7232,12,12),(58937,12,15),(0x851b9,12,16),(0x1415cc,12,56),(0x80bd1,12,57),(27693,13,45),(2183,14,43),(0x2d918,20,36),(0x50acb,22,36),(0x68e1f,23,55),(47236,25,46),(0x607d8,25,52),(0x2b1a8,25,59),(0x4d82c,31,55),(65835,32,43),(12861,32,55),(82889,32,57),(0x1af1d1,35,36),(69436,35,38),(0x2ea98,35,46),(0x84730,35,56),(0x89ae6,35,57),(0xd7f7f,35,59),(0x16981c,36,36),(55421,36,39),(0x183934,36,49),(0x20dbb9,36,52),(0x2e236,36,55),(0xa0639,36,56),(0x278fe0,36,59),(6721,37,43),(257,38,43),(44646,38,46),(36532,38,52),(0x197cf,38,55),(2620,39,43),(68422,39,52),(23554,39,59),(66719,43,46),(9834,43,49),(35950,43,58),(0x21213,44,45),(0x6ff0b,44,59),(0x10818a,45,55),(0x5dffd,45,57),(0x29cbe2,46,56),(15309,46,59),(0xd3911,49,55),(0x15417c,50,50),(0x75838,50,55),(0xf8f75,52,52),(0x15fe0c,52,55),(0x3fa9a,52,59),(0xdd80d,55,55),(0x149fff,55,58),(0x31f9d3,56,59),(0x2a81c,57,57),(96655,57,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1124,![39,20,-19,0,8,-29,40,-14,-5,-4,0,9,0]),(411,![19,2,-36,0,-4,35,7,16,13,10,0,-40,0]),(62342,![2,2,-3,0,2,-1,-4,-3,1,1,-1,2,0]),(2115,![16,-6,10,0,22,-40,28,-5,-5,-3,1,7,0]),(163,![19,-23,-13,0,22,7,-4,14,17,8,3,-40,0])]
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
theorem conclusion : AffineWireTree.Solves t1991 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1991

namespace W113Vega13.C04.N1992
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1992
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1992.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x7874d,0x110020000111,[.raw 2 0x35fffd5 10 0x1320201380206020306]⟩,⟨2,45320,0x210010000111,[.raw 2 0x3df7fd5 19 0x13202323a19381937012b012732236403320f]⟩,⟨2,43843,0x11010100120,[.raw 2 0x3d777df 21 0x193819373234012b01273223320d012f0224020306]⟩,⟨2,30795,0x1011010100120,[.raw 2 0x1d777df 21 0x19381937322e012b01273223320d01330224020306]⟩,⟨2,68241,0x101001010021,[.raw 2 0x377ddfd 21 0x1330219381937322e012b01276424322364033211]⟩,⟨2,7462,0x100101011021,[.raw 2 0x37ddd7d 21 0x133022402030619381937322e012b01273223320d]⟩,⟨2,73509,0x210110101100,[.raw 2 0x3dd775f 8 0x131020304012f02]⟩,⟨2,76418,0x1210110101100,[.raw 2 0x1dd775f 10 0x131020c020306013302]⟩,⟨2,84340,0x100101111200,[.raw 2 0x37dd57f 11 0x1930012b01261907012e02]⟩,⟨2,4207,0x1210101111000,[.raw 2 0x1ddd57f 33 0x137020c047d3b04a63902de3402ac333231032a07271e1c64182812321105d517]⟩,⟨2,9989,0x1100101111200,[.raw 2 0x17dd57f 13 0x1930012b0126320c1909013402]⟩,⟨2,23352,0x1100101211001,[.raw 2 0x17ddd7d 19 0x130020c04193819373234012b01273223320d]⟩,⟨2,39135,0x201001010011,[.raw 2 0x3f7ddf5 10 0x133020131020c020306]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1992.length) := [(3750,0,0),(7951,0,1),(7329,0,2),(7278,0,3),(7363,0,4),(7466,0,5),(7349,0,6),(7138,0,7),(7559,0,8),(7519,0,9),(7442,0,10),(7539,0,11),(7422,0,12),(3935,1,1),(6724,1,2),(7159,1,3),(7708,1,4),(7559,1,5),(6874,1,6),(6865,1,7),(7551,1,8),(7659,1,9),(7405,1,10),(7680,1,11),(7599,1,12),(4089,2,2),(7897,2,3),(7656,2,4),(7650,2,5),(7584,2,6),(8215,2,7),(7110,2,8),(7269,2,9),(7407,2,10),(7046,2,11),(7583,2,12),(3891,3,3),(7267,3,4),(7744,3,5),(7661,3,6),(7986,3,7),(7252,3,8),(7234,3,9),(7502,3,10),(7357,3,11),(7456,3,12),(0x2b7dd,3,35),(35363,3,39),(64269,3,43),(0x1bbca,3,44),(0x9707c,3,50),(0x74d4f,3,55),(0x4cb9df,3,56),(0x8751c,3,57),(0x3320a4,3,59),(3454,4,4),(7654,4,5),(7078,4,6),(7345,4,7),(7340,4,8),(7337,4,9),(7437,4,10),(7900,4,11),(7411,4,12),(3726,5,5),(7835,5,6),(7719,5,7),(7361,5,8),(7310,5,9),(7486,5,10),(7193,5,11),(7451,5,12),(3742,6,6),(7881,6,7),(7359,6,8),(7315,6,9),(7575,6,10),(7796,6,11),(7505,6,12),(0x361585,6,59),(4172,7,7),(7172,7,8),(7153,7,9),(7512,7,10),(7169,7,11),(7428,7,12),(3824,8,8),(7613,8,9),(7545,8,10),(7949,8,11),(7464,8,12),(3783,9,9),(7523,9,10),(7893,9,11),(7447,9,12),(3759,10,10),(7553,10,11),(7464,10,12),(0x54416a,10,57),(3579,11,11),(7477,11,12),(3707,12,12),(0x4a7e6,12,24),(13487,12,38),(22650,13,45),(0x252e6,13,46),(23610,14,43),(0xd40ac,14,55),(10248,15,43),(0x50523,15,46),(44453,17,43),(0x54454,17,55),(0x74623,21,36),(0x4a57c,22,36),(9603,22,43),(0x3618a,22,55),(0x6dd01,23,36),(0x65113,24,35),(0x27680,24,36),(0x421db,24,55),(0x4f339,26,36),(58497,28,55),(16568,31,43),(0x95254,31,55),(31095,32,43),(0x1120a8,32,55),(0xbf177,32,56),(0x2cc53,32,59),(0xa01f0,33,55),(20326,35,38),(0x4fb8e,35,52),(0x1500ef,35,56),(88218,35,59),(45642,36,39),(0x97f8e,36,49),(0x1ac5ab,36,56),(0xf6671,36,57),(46560,38,46),(164,39,43),(84132,39,46),(42050,39,52),(0x106cac,40,59),(194,43,43),(11312,43,45),(70572,43,57),(45025,43,59),(0x5b6f6,44,45),(0x51fab,45,55),(91184,45,56),(0x158a7e,45,59),(0xae5b9,46,55),(0x534b3,46,56),(0x232fe4,46,59),(52741,47,52),(0x2c53d,50,50),(0xc7708,50,59),(0x143592,51,52),(0x3f6a6,52,55),(0x15363f,52,56),(0xdf58b,52,57),(0xc39af,52,59),(0x1bfd76,55,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(4202,![16,2,-3,-7,5,-31,1,-11,-8,-8,-2,40,1]),(343,![12,19,-10,-3,40,-34,32,-17,17,17,0,-31,0]),(223,![20,13,-7,9,-5,-30,17,5,-17,-17,0,40,0]),(827,![23,39,-40,-16,19,-12,-1,-39,15,15,0,-6,0]),(6932,![7,4,-7,-4,-12,-11,-8,0,-11,-11,0,40,0]),(1040,![7,16,-21,-28,12,-40,-4,-38,23,23,0,24,0]),(1350,![1,-11,20,6,27,-27,40,2,9,9,0,-34,0])]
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
theorem conclusion : AffineWireTree.Solves t1992 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1992

namespace W113Vega13.C04.N1993
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1993
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1993.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 23 → CachedRows.Data := ![⟨2,0xfbf1c7865fcf1509a75ec,0x110020000111,[.raw 2 0x35fffd5 10 0x1320201380206020306]⟩,⟨2,0x3e0b5636b272fede4da20,0x110020001111,[.raw 2 0x35fff55 10 0x1320203040138020604]⟩,⟨2,0x22773f0487c0f6be715e00,0x110010000112,[.raw 2 0x35f7fd7 8 0x132020128020c04]⟩,⟨2,0x9c0333b708e7133456cb8,0x110010001112,[.raw 2 0x35f7f57 10 0x1320203040135020c04]⟩,⟨2,0x2274639e4f7057679b1736,0x1110010000112,[.raw 2 0x15f7fd7 8 0x132020c04012802]⟩,⟨2,0x162d91defc874eed17c428,0x200010000111,[.raw 2 0x3ff7fd5 10 0x139020137020c020906]⟩,⟨2,0xa4a0dcdf1e435d8f2ea40,0x1011010000211,[.raw 2 0x1d77ff5 11 0x12e021930012b01261907]⟩,⟨2,0x1160b4444eb1db6cc5cddc,0x11010000211,[.raw 2 0x3d77ff5 13 0x134021930012b0126320c1909]⟩,⟨2,0x1e4a4935099ce9bf21989c,0x11010000112,[.raw 2 0x3d77fd7 8 0x134020130020c04]⟩,⟨2,0x488e1bfd0f55e4dfb7660,0x11010200110,[.raw 2 0x3d77fd7 19 0x193819373234012b01273223320d0130020c04]⟩,⟨2,0x65779623108a79ae2bd3c,0x11010101120,[.raw 2 0x3d7775f 10 0x13a020904012f022404]⟩,⟨2,0x4c3235144c3b678168c30,0x1011010100120,[.raw 2 0x1d777df 21 0x19381937322e012b01273223320d01330224020306]⟩,⟨2,0x5a527512ade93b9175c4,0x10010101120,[.raw 2 0x3df775f 37 0x13a02193807cf2f01962e062b052a062706d2243c1f01dc1d01a01832177812321008e51b]⟩,⟨2,0x177c2522f36014edb75d78,0x210110101100,[.raw 2 0x3dd775f 8 0x131020304012f02]⟩,⟨2,0x7769cf14711cf30fd50ac,0x1210110101100,[.raw 2 0x1dd775f 10 0x131020c020306013302]⟩,⟨2,0xa21925e5ced7502422966,0x101001010021,[.raw 2 0x377ddfd 36 0x1330202a73a1936192d012b04ce241e211e171e150194143210140f140d03ea0c05e41b]⟩,⟨2,0x5097b235b1823cede1a9a,0x101001011021,[.raw 2 0x377dd7d 23 0x133020304193a19381937192e012b012a3224320c3211]⟩,⟨2,0x1f6e75fa628b012898d2f2,0x1101001010021,[.raw 2 0x177ddfd 21 0x12f020f3a05350a24021f021d0218021402101411]⟩,⟨2,0x29396447f2d8b2f2524124,0x10010201110,[.raw 2 0x3df7f57 23 0x13a020f350a330f311e2f192d012a0129012610125013]⟩,⟨2,0x3fac631f13397f8b70074,0x110101120,[.raw 2 0x3fd775f 25 0x193a19391938012b192801273224320332110137012f012e06]⟩,⟨2,0xa774e5933ef98465e3d2,0x1100101111200,[.raw 2 0x17dd57f 13 0x1930012b0126320c1909013402]⟩,⟨2,0x1099d03fe365147a9d64ee,0x1001120110000,[.raw 2 0x1f5f5ff 10 0x1380201320206020306]⟩,⟨2,0xe0afc672ffbc03e319f24,0x1001120111000,[.raw 2 0x1f5f57f 10 0x1380203040132020604]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1993.length) := [(0x7f27d4ac4bd5211219376,3,42),(0xd2b943662944a06f000c4,6,38),(0x1bba1ba2f96ae1046cdf26,12,38),(0x80efac60db522f02408bc,12,39),(0x239f7377b9b62c7357d718,12,43),(0x192032e0d8bc4101f4693c,13,13),(0x2ef5c87f6a2d661083eea4,13,23),(0x26afcfa2a96ae6cb5e3800,13,32),(0x42cae3418ffc3c32541d2,13,38),(0x6aabbd7015e872fecb904,13,43),(0x3dc2b4d7cfda3181e6bb8c,13,45),(0x510ed81d76a1b915de058a,13,46),(0xa7b3c050910d8f7f301820,13,52),(0x1a793024b0f9bb353d1a70,14,57),(0xf1d2749d146bda404d28,15,45),(0x97b5f4afc8d2a483206e2,18,57),(0x47fbf861a9125e3e52a314,20,36),(0x5be9313f9be5b6bc447f5a,20,58),(0x5073587c2cc43f85dac4f8,21,36),(0x2b9e3a6628d2c9d88a0b8,21,44),(0x7a6ce4aed8436a25034,21,57),(0x6591302dfbfc8df88056e6,21,58),(0x19f67a00b24f3d3b0d3838,22,36),(0x3c96397524a972fb2a4514,22,57),(0x24d28134c31677284ae3ec,22,58),(0xfb9a3cc973ee06b9e9afc,23,23),(0x17890f70c29b96f4075864,23,25),(0x449e03abe49acf0992a290,23,36),(0x16c82a6ff2e61c5797019c,23,52),(0x641ee6f052ae644af484e,23,58),(0x2dccb63efe33a0861aa228,24,46),(0xbf85287c40027a783b942,24,56),(0x1310076c959517250f336a,24,58),(0xf68af88ff63872df55aec,25,52),(0x5f235521471e217d4fdf74,26,58),(0x2525722c7fad852e18ce4,29,29),(0x1f8336df6f65ef25beb322,29,40),(0x3459f0a398053eb4337a4,29,43),(0x1b5474e72da013dc617658,29,52),(0x6ea71fc1de0ddb45291b4e,31,46),(0xbc2af5d7c0fab6402e4534,31,58),(0x76906f06fabfe6dd5e00,32,38),(0x4a02c726f16eb2c407ea2e,32,55),(0xbd2bcb9ab5e1654f2a5918,32,57),(0x76a7550bc1872b78120a78,33,36),(0x6e1ff1569a81ce46c2c9c6,33,55),(0xb9207b9b5b44a8d53f782,36,38),(0x40a79e194360c343f9700,36,39),(0xb8a79760b0483fd6d3916,36,42),(0x873d6cbf1a8c8bcbb734,38,38),(0x1555113b9d83f09311b2c,38,43),(0x18317a22d3386a931843b4,38,58),(0x1b3059ebc7e8621e6b25,39,39),(0x1c7e3833421f50a88d61,39,43),(0x31c4f41dd41b85b6d2a8f,39,46),(0x149fddebcfd0d580fbc8bc,39,53),(0x7bfe33e3938eea6956d3,39,57),(0x9f83b24484fc80fceb221,42,57),(0x8fb7242f1a319a7c04a9f,42,58),(0x105d53183a671d21d1893,43,43),(0xf75b7d88e7637418ddb9,43,47),(0x12380531e5d7d813b7e6a5,43,50),(0x10410b4fcf237c1e43826,43,55),(0x9c9db9d76adeef23928c4,43,56),(0x92891af05cebf78714247e,44,53),(0x9cec6b3fb22d47403af93,45,55),(0x11590dd08e617ab2b987bb7,45,56),(0x7c1277384bba8243268883,47,47),(0x157b75b3f686f314df9a71c,53,56)]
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
theorem conclusion : AffineWireTree.Solves t1993 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1993

namespace W113Vega13.C04.N1995
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1995
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1995.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x61a31,0x110010000112,[.raw 2 0x35f7fd7 8 0x132020128020c04]⟩,⟨2,2465,0x1001101111002,[.raw 2 0x1f5d57f 8 0x128020c04013202]⟩,⟨2,42575,0x1001101111200,[.raw 2 0x1f5d57f 25 0xf3a19390f2e052d022b142801260a171011020e5515013202]⟩,⟨2,0x24ba3,0x1010110101120,[.raw 2 0x1dd775f 21 0x19381937322e012b01276424322364033211013302]⟩,⟨2,67189,0x1000120111100,[.raw 2 0x1fdf55f 12 0x13a01380132020308012c02]⟩,⟨2,19094,0x1101111002,[.raw 2 0x3f5d57f 8 0x128020132020c04]⟩,⟨2,154,0x1210110101100,[.raw 2 0x1dd775f 10 0x131020c020306013302]⟩,⟨2,61722,0x101001010021,[.raw 2 0x377ddfd 21 0x1330219381937322e012b01276424322364033211]⟩,⟨2,0x1b66e,0x201001010011,[.raw 2 0x3f7ddf5 10 0x133020131020c020306]⟩,⟨2,2672,0x1000120110100,[.raw 2 0x1fdf5df 12 0x13a0138013206012c020304]⟩,⟨2,14061,0x100101111200,[.raw 2 0x37dd57f 11 0x1930012b01261907012e02]⟩,⟨2,88467,0x100101211001,[.raw 2 0x37ddd7d 17 0x1300219381937322e012b01273223320d]⟩,⟨2,39007,0x1011010100120,[.raw 2 0x1d777df 21 0x19381937322e012b01273223320d01330224020306]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1995.length) := [(1913,0,0),(5131,0,1),(5069,0,2),(4132,0,3),(3778,0,4),(4178,0,5),(4021,0,6),(3920,0,7),(4147,0,8),(4124,0,9),(4051,0,10),(4156,0,11),(4165,0,12),(1611,1,1),(3236,1,2),(4352,1,3),(4993,1,4),(4387,1,5),(4204,1,6),(4319,1,7),(4292,1,8),(4381,1,9),(4278,1,10),(4343,1,11),(4429,1,12),(1657,2,2),(4327,2,3),(5075,2,4),(4295,2,5),(4326,2,6),(4511,2,7),(4208,2,8),(4341,2,9),(4290,2,10),(4249,2,11),(4391,2,12),(0x5ae214,3,3),(4135,3,4),(4302,3,5),(4287,3,6),(4274,3,7),(4311,3,8),(4274,3,9),(4298,3,10),(4294,3,11),(4273,3,12),(0x51c3e,3,15),(0x31b31,3,20),(0x73a76,3,22),(0x6d8a5,3,24),(0x5e5b24,3,35),(0xf1214a,3,36),(97305,3,43),(0x402bb8,3,46),(0x24c2b1,3,49),(0x473337,3,57),(0xa292b,3,58),(2004,4,4),(4042,4,5),(4239,4,6),(4126,4,7),(4141,4,8),(4034,4,9),(4095,4,10),(4008,4,11),(4019,4,12),(2177,5,5),(4197,5,6),(4176,5,7),(4304,5,8),(4271,5,9),(4289,5,10),(4368,5,11),(4324,5,12),(2234,6,6),(4501,6,7),(4270,6,8),(4237,6,9),(4324,6,10),(4217,6,11),(4204,6,12),(8379,6,55),(2320,7,7),(4125,7,8),(4164,7,9),(4273,7,10),(4238,7,11),(4294,7,12),(0x13cb5c,7,52),(2264,8,8),(4370,8,9),(4400,8,10),(4227,8,11),(4159,8,12),(2167,9,9),(4355,9,10),(4324,9,11),(4215,9,12),(2185,10,10),(4305,10,11),(4251,10,12),(2213,11,11),(4353,11,12),(2159,12,12),(0x6b497,12,18),(0xdd4df,12,35),(0xddfbe,12,49),(0x286c70,12,50),(0x3383d9,12,51),(0xa2114,13,58),(23788,17,43),(3189,18,43),(0xebc13,18,55),(0x5a202,22,35),(0x6f980,23,35),(0x34fa8,23,36),(0x829db,25,52),(0x21f53,25,58),(1599,29,43),(16834,32,43),(0x1711dd,32,50),(0x3a7eb,32,55),(0x607685,35,36),(74398,35,39),(0x194bf,35,49),(0x233840,35,56),(0x1c26e,35,57),(0x6689c4,36,36),(0x1c09b,36,39),(0xab3cb,36,40),(0x1901dd,36,49),(0x1d31e5,36,52),(0x127348,36,56),(0x138d84,36,57),(0x101d1a,36,58),(33699,38,52),(44475,38,55),(20840,38,57),(26932,38,58),(1222,39,43),(21451,39,52),(38940,39,57),(11713,39,58),(232,40,55),(129,43,43),(37892,43,46),(30864,43,49),(28872,43,50),(29887,43,52),(0xfb129,44,52),(38259,44,57),(2381,45,45),(0x653ac,45,50),(0x839ee,45,56),(0x1c7f2f,46,50),(0x83ccd,50,57),(0xfd73f,51,55),(0x416d7,52,52),(0x2238be,52,55),(0x11f075,52,56),(0x4ac7f,55,57),(0x11bae7,55,58),(0x168748,56,57),(0x9fa6d,56,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(509,![15,14,-10,0,-18,15,-29,-40,12,11,2,13,2]),(16440,![0,1,0,0,-4,1,4,0,0,0,0,0,0]),(0x30fa8,![4,1,-4,0,2,-3,3,-1,-2,2,0,2,-1]),(1410,![8,5,6,0,-11,13,-8,12,-40,-11,-17,25,24])]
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
theorem conclusion : AffineWireTree.Solves t1995 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1995

namespace W113Vega13.C04.N1996
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1996
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1996.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0xcb2693bb7a87b9dd52,0x110010000112,[.raw 2 0x35f7fd7 8 0x132020128020c04]⟩,⟨2,0x238bfb5185564f711de,0x1110010000112,[.raw 2 0x15f7fd7 8 0x132020c04012802]⟩,⟨2,0x23d269a1ba91ecbc5f4,0x110020000111,[.raw 2 0x35fffd5 10 0x1320201380206020306]⟩,⟨2,0x1a7557174744427cb52,0x1110010000211,[.raw 2 0x15f7ff5 13 0x132020c04012b192801261907]⟩,⟨2,0x21521abf2316247d82a,0x110020001111,[.raw 2 0x35fff55 10 0x1320203040138020604]⟩,⟨2,0x815b5c9af7f85acf5c,0x1101001010021,[.raw 2 0x177ddfd 21 0x12f02193819373234012b01276424322364033211]⟩,⟨2,0xd462511a533bac93e8,0x200101111100,[.raw 2 0x3fdd55f 13 0x1930012b01261907013a020c04]⟩,⟨2,0x69d10a930792ab61da,0x1200101111100,[.raw 2 0x1fdd55f 13 0x1930012b0126320c1909013a02]⟩,⟨2,0x249cf3859c38619cf2,0x1100101111200,[.raw 2 0x17dd57f 13 0x1930012b0126320c1909013402]⟩,⟨2,0x1bf4e8818055798fe2,0x11010000211,[.raw 2 0x3d77ff5 13 0x134021930012b0126320c1909]⟩,⟨2,0x8ac970a2b26f91eb8,0x10110101120,[.raw 2 0x3dd775f 21 0x193819373234012b01276424322364033211012f02]⟩,⟨2,0x5640da82e826aa4d14,0x201001010011,[.raw 2 0x3f7ddf5 10 0x133020131020c020306]⟩,⟨2,0x36e18b444050aa3610,0x1201001010011,[.raw 2 0x1f7ddf5 8 0x12f020131020304]⟩,⟨2,0x2fb1fe3fa9fff0d462,0x11010100120,[.raw 2 0x3d777df 21 0x193819373234012b01273223320d012f0224020306]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1996.length) := [(0x103999b3cc33b88e130,3,13),(0xdd70ee1d4858467378,3,15),(0x7fc7bb0d5fa87b76c8,3,20),(0x13792159e7356187aac,3,24),(0x5211e13da8604bb5ab4,3,25),(0x10a3d7ab5be47d1e362,3,38),(0x85d6161076bade942d6,3,56),(0xbb002d82836ba909458,6,56),(0x757e8faaea8c96e58e4,12,17),(0x1839b1a9fb3f6bc5698c,12,18),(0x923cf620a7772a5218c,12,28),(0xd3ed1e05b180d5c5944,12,33),(0x8b82200942fc7cad7d0,13,36),(0xfb0ba5f878fbba39010,13,52),(0xf588ee1f40e3579bc,14,43),(0x4af003ed483c6752fc2,14,58),(0x465094a834549fa1a1c,15,35),(0x5c5e49d485e914ec34,15,43),(0x8bd7d00e940e6f03e4,15,46),(0x4965c47c6e4fa839778,15,50),(0x2b45c64f129dbcce368,16,35),(0x39f39fcc1728b8283c,16,43),(0x12fac9a5d0fd480d050,16,45),(0x311c9ce0f6c381db266,16,52),(0x67c4c829d341abc95c,17,43),(0x8b9d872c4348418e9fa,17,55),(0x4478b5d291019282310,18,35),(0x471a794787dad28cc6,18,43),(0x1430fa147d38d5f5b98,18,45),(0x504c0acce7eb12d2fe2,18,58),(0xd0b8604de7b8da070,19,43),(0x2eb8bb30587724a4904,20,36),(0x40b399f344d0bd1b2ac,21,36),(0x70db4ee58ca5d8b9ba,21,55),(0x1047d3445e782e42d0,21,58),(0x4aff4c9d0bf11c2851c,22,36),(0x1a628ea47fb02ac90e0,22,55),(0x16e0d6ea8ba268b569dc,23,36),(0x44ac661a1d9fbb15a7e,24,52),(0xc5fd19606e4185f083a,24,57),(0x2045a1ce2c0ebdd5278,25,25),(0x5241c4fa0e639b96306,25,52),(0xba99ce31d355aaaeb96,25,57),(0x7c8a9b8d0f45a56da4,26,36),(0x3380c71cfe8c94062e,27,43),(0xf8b38b99b0bbab980,28,43),(0x6c0c7514cd79365865e,28,55),(0x1254e27594713ce2a828,28,58),(0x4f8bebf9bc050cb372,30,57),(0x181419206cbe1491678,31,46),(0x4a5dd671fc07af95d8c,31,57),(0x1837eca96e7e86a8b7a,31,58),(0x1dcd9110302f7bf6128,32,55),(0x15964916c159398bd80,32,56),(0x7d30cac84037590b10,33,36),(0x1d67027aab46085e7e,33,43),(0xbba516009722dd47b9e,33,55),(0x24391bc83013cc53da8,33,58),(0x1444ffb9dd267e7b89c,34,35),(0x28423c2a9d85ee66bd8,34,45),(0xda1adff013d241ce26,36,41),(0x4ca99dbe61feb0ad76,38,57),(0x14b5fe5fa5635730be1,39,52),(0x2d3741b8a6e36c35fc,39,57),(0x57d982de69ddbf681,42,43),(0xb4c2e3ff4c880b891d,42,55),(0x2cac147f3144ab18d,43,43),(0xc63fec35f2a640fd3c,43,50),(0xc649febd8a3ebd51ba,43,58),(0xf994d922d53a78bc4e,45,49),(0x495ef8abf2f2dd51440,45,56),(0x12f3d4e0432616c17416,45,58),(0x55f0cd2971b1a21745a,47,47),(0x3de63ecbae175a9a611,48,57),(0xc3e8146d490d5ba3586,48,58),(0xf218dc149fe2cd546e,50,50),(0x180a8e5dc39a477ce49,51,57),(0x6be07b7a3944bd415b4,52,56)]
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
theorem conclusion : AffineWireTree.Solves t1996 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1996

namespace W113Vega13.C04.N1999
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1999
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1999.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x31898,0x1110010000112,[.raw 2 0x15f7fd7 10 0x1340132012e06012802]⟩,⟨2,0x23dc7,0x110010000112,[.raw 2 0x35f7fd7 10 0x132020134012e012806]⟩,⟨2,73606,0x210010000111,[.raw 2 0x3df7fd5 8 0x132020134020904]⟩,⟨2,0x1bb61,0x110210000110,[.raw 2 0x35f7fd7 10 0x135020134012e012806]⟩,⟨2,0x6512b,0x201001010011,[.raw 2 0x3f7ddf5 12 0x1330201340131012e020308]⟩,⟨2,1207,0x1201001010011,[.raw 2 0x1f7ddf5 8 0x12f020131020304]⟩,⟨2,19259,0x1210110101100,[.raw 2 0x1dd775f 12 0x1340131012e020308013302]⟩,⟨2,28636,0x1110010200110,[.raw 2 0x15f7fd7 12 0x1350134012e022308012802]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1999.length) := [(12862,0,0),(26397,0,1),(26879,0,2),(26375,0,3),(25863,0,4),(24901,0,5),(26095,0,6),(26673,0,7),(26494,0,8),(26441,0,9),(26571,0,10),(26535,0,11),(26179,0,12),(12789,1,1),(27478,1,2),(26382,1,3),(26256,1,4),(25222,1,5),(26458,1,6),(27816,1,7),(25161,1,8),(26218,1,9),(27456,1,10),(25800,1,11),(25700,1,12),(13274,2,2),(26213,2,3),(24830,2,4),(26148,2,5),(25530,2,6),(26004,2,7),(25748,2,8),(27099,2,9),(27100,2,10),(25924,2,11),(25310,2,12),(13072,3,3),(26253,3,4),(26147,3,5),(26143,3,6),(26158,3,7),(26133,3,8),(26171,3,9),(0x738cd9,3,10),(26106,3,11),(26161,3,12),(0x4675b,3,16),(0xe638c,3,20),(29775,3,21),(0x1964f,3,25),(0x3f03b,3,30),(0x279b95,3,35),(0x653770,3,36),(52482,3,39),(0x234f8,3,43),(0x33b66b,3,46),(87635,3,53),(0x358334,3,54),(13069,4,4),(27290,4,5),(26388,4,6),(24930,4,7),(27536,4,8),(26149,4,9),(25192,4,10),(26778,4,11),(26708,4,12),(13140,5,5),(26795,5,6),(26324,5,7),(27038,5,8),(25538,5,9),(25198,5,10),(26518,5,11),(27190,5,12),(13040,6,6),(24816,6,7),(26320,6,8),(26154,6,9),(25828,6,10),(27222,6,11),(26488,6,12),(12850,7,7),(26104,7,8),(27801,7,9),(26744,7,10),(25824,7,11),(25906,7,12),(12739,8,8),(25790,8,9),(26099,8,10),(26341,8,11),(26692,8,12),(13146,9,9),(26590,9,10),(24934,9,11),(26001,9,12),(13254,10,10),(25412,10,11),(25538,10,12),(0x52c48,10,18),(0x204f62,10,23),(0x42ff4,10,24),(0x5676e,10,35),(0x3cfab,10,38),(0x126d43,10,40),(0x355f21,10,44),(0x155ef0,10,46),(0x513539,10,49),(0x39c54e,10,50),(0x3595ee,10,54),(13213,11,11),(26110,11,12),(13338,12,12),(0x76c94,12,32),(0x33bc0,13,24),(0x3608e,13,40),(0x4088e,13,46),(0x6317d,13,54),(54070,15,54),(0x27662,16,54),(60898,20,25),(23389,20,44),(56599,20,50),(0x3fc77,20,52),(1640,22,25),(0x40362,22,36),(61387,22,51),(2063,23,43),(0x33c5f,24,36),(0x21d20,24,50),(24114,25,39),(0xbbbc3,25,46),(0x24204,25,49),(0x2cb09,32,50),(0x33fcf,32,52),(0x95a87,34,35),(0x2560a2,34,54),(0x319519,35,36),(0x5cae4,35,40),(0x2e528,35,54),(0x45d4a2,36,36),(86595,36,39),(0x372305,36,46),(0x18e5c7,36,49),(1216,37,43),(5135,38,43),(2262,39,43),(33072,39,51),(23546,39,54),(0x8eeea,40,44),(10870,40,50),(0x130527,40,51),(0x2acf6,40,52),(28482,43,44),(0x20246,43,46),(0x1a949,43,49),(30801,43,50),(40867,43,54),(0xa635b,45,52),(0x241598,47,54),(0x53554,51,54),(0x4c69c,52,52),(0x9a1e3,52,54),(0x17d0ce,53,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(596,![1,32,-24,0,-26,16,-24,-40,14,29,-1,16,0]),(44766,![1,2,-3,0,-4,1,3,3,2,-2,0,-1,0]),(58356,![1,-1,-3,0,2,-2,3,0,1,4,1,-1,-2]),(241,![19,34,33,0,-30,-40,-2,4,-21,-2,23,3,-32]),(0x32f11,![0,2,-2,0,1,-1,0,-4,1,4,0,0,0]),(91,![40,-9,-25,0,8,36,-4,-6,-28,3,13,-10,-8]),(116,![19,20,-21,0,-35,10,25,6,40,-12,-24,-29,-18]),(60,![10,23,22,0,-24,-17,-31,37,-14,37,27,-40,-10])]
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
theorem conclusion : AffineWireTree.Solves t1999 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1999

namespace W113Vega13.C04.N2001
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2001
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2001.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x19290,0x1110010000112,[.raw 2 0x15f7fd7 10 0x1340132012e06012802]⟩,⟨2,49573,0x110010000112,[.raw 2 0x35f7fd7 10 0x132020134012e012806]⟩,⟨2,0x3c67c,0x110020000111,[.raw 2 0x35fffd5 8 0x132020136020604]⟩,⟨2,42077,0x210010000111,[.raw 2 0x3df7fd5 8 0x132020134020904]⟩,⟨2,0x1e4c0,0x1210110101100,[.raw 2 0x1dd775f 14 0x137013601340131012e0a013302]⟩,⟨2,44357,0x110210000110,[.raw 2 0x35f7fd7 10 0x135020134012e012806]⟩,⟨2,0x35bc9,0x101001010021,[.raw 2 0x377ddfd 21 0x1330219373236192e012b012764243223320a3211]⟩,⟨2,38459,0x201001010011,[.raw 2 0x3f7ddf5 14 0x133020137013601340131012e0a]⟩,⟨2,91082,0x1201001010011,[.raw 2 0x1f7ddf5 10 0x12f0201370136013106]⟩,⟨2,13793,0x110021000111,[.raw 2 0x35fdfd5 8 0x132020604013602]⟩,⟨2,5236,0x1010110101120,[.raw 2 0x1dd775f 21 0x19373236192e012b012764243223320a3211013302]⟩,⟨2,2488,0x100101010021,[.raw 2 0x37dddfd 21 0x13302240419373236192e012b01273223320a320f]⟩,⟨2,18258,0x100101111200,[.raw 2 0x37dd57f 11 0x1930012b01261907012e02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2001.length) := [(4141,0,0),(8084,0,1),(8822,0,2),(8423,0,3),(8992,0,4),(8162,0,5),(9118,0,6),(9185,0,7),(8237,0,8),(8276,0,9),(8637,0,10),(8545,0,11),(8578,0,12),(4011,1,1),(8756,1,2),(9199,1,3),(9830,1,4),(7886,1,5),(8816,1,6),(9071,1,7),(7913,1,8),(7978,1,9),(8273,1,10),(8131,1,11),(8370,1,12),(3836,2,2),(9059,2,3),(8311,2,4),(8910,2,5),(7709,2,6),(7717,2,7),(8861,2,8),(8798,2,9),(8360,2,10),(8452,2,11),(8458,2,12),(4098,3,3),(8056,3,4),(8548,3,5),(8296,3,6),(8258,3,7),(8535,3,8),(8537,3,9),(8423,3,10),(8443,3,11),(8395,3,12),(0x1e8c23,3,35),(0x44a2e8,3,36),(0x249d26,3,46),(0x8c9df,3,49),(3462,4,4),(9195,4,5),(7526,4,6),(7187,4,7),(9204,4,8),(9070,4,9),(8537,4,10),(8701,4,11),(8322,4,12),(4072,5,5),(9253,5,6),(9465,5,7),(8156,5,8),(8255,5,9),(8596,5,10),(8456,5,11),(8690,5,12),(3980,6,6),(7685,6,7),(9207,6,8),(9017,6,9),(8641,6,10),(8857,6,11),(8722,6,12),(3702,7,7),(9332,7,8),(9131,7,9),(8630,7,10),(8870,7,11),(8737,7,12),(4087,8,8),(8313,8,9),(8615,8,10),(8471,8,11),(8553,8,12),(4219,9,9),(8627,9,10),(8483,9,11),(8376,9,12),(0x17e522,9,36),(4300,10,10),(8624,10,11),(8567,10,12),(0x17051a,10,14),(0x627f4,10,18),(0x89d5a,10,23),(0x17b450,10,24),(46806,10,39),(0x49877d,10,40),(0x16584d,10,44),(0x157bef,10,46),(0x2fb068,10,49),(4319,11,11),(8685,11,12),(4508,12,12),(0x2936b,13,32),(42757,13,46),(10079,14,43),(0x91114,16,55),(3998,17,43),(6249,18,43),(6792,21,25),(0x4541d,21,54),(10994,22,55),(0x74f62,24,35),(17177,24,43),(75551,24,52),(0x6474d,25,40),(0x702f5,25,46),(0x1a9fc,25,49),(0x3c1e2,26,55),(0x781a3,29,51),(0xb72b6,29,55),(57300,32,32),(2153,32,38),(0x3a0c4,32,44),(25452,32,50),(49472,32,53),(0x21f03,33,55),(0x311065,34,36),(0x21aa6,34,55),(94315,35,39),(0x39ce3e,35,50),(0x2e89a,35,51),(0x1a2580,35,52),(0x31977,35,55),(75298,36,39),(0xc389c,36,44),(0xc1e50,36,46),(0x1eac3f,36,49),(99956,36,50),(0x153c27,36,53),(0xc568c,36,54),(2666,38,43),(1153,39,43),(12132,39,45),(3317,39,46),(7012,39,54),(1408,40,43),(0x159787,40,52),(0x1159b4,40,54),(2321,42,43),(47280,43,46),(11580,43,49),(5551,43,55),(0x61a42,44,45),(0x1a8e96,44,46),(0x91f9a,45,52),(0x53175,46,46),(0xe4ece,46,52),(0x1d0083,46,54),(0x5eb93,49,50),(0x213cf,49,54),(0x60197,50,55),(35605,55,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(636,![19,23,-24,-5,-40,26,-30,-39,24,18,1,8,1]),(0x21060,![1,-1,1,-3,4,-2,-4,-3,-1,-1,0,3,1]),(2827,![5,5,-3,-6,-12,3,6,7,-5,-21,-3,8,40]),(68012,![4,-1,-3,-1,1,0,1,1,1,-1,0,0,-1])]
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
theorem conclusion : AffineWireTree.Solves t2001 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2001

namespace W113Vega13.C04.N2003
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2003
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2003.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x113bb741d6ea00cd69bae8,0x210010000111,[.raw 2 0x3df7fd5 8 0x132020134020904]⟩,⟨2,0x2a8e7b07dfb243952ad04,0x110010000112,[.raw 2 0x35f7fd7 10 0x132020134012e012806]⟩,⟨2,0x2aa8a7488a1d133fd58b0,0x1110010000112,[.raw 2 0x15f7fd7 10 0x1340132012e06012802]⟩,⟨2,0x25f2660fd378218b477d0,0x110020000111,[.raw 2 0x35fffd5 8 0x132020136020604]⟩,⟨2,0x376bf9bd095bac641e7ec,0x1011010000112,[.raw 2 0x1d77fd7 6 0x12e02013002]⟩,⟨2,0x12266ba0a7c8ac6fa5098,0x110020001111,[.raw 2 0x35fff55 10 0x1320203040137020604]⟩,⟨2,0x1e4de4364108ef59323fc,0x1101001010021,[.raw 2 0x177ddfd 30 0x12f0201f5386e35192d02296e2801aa240a210a1f0a1e0a18361402fc17]⟩,⟨2,0x17952ed549866af79a898,0x110021001111,[.raw 2 0x35fdf55 10 0x1320206020306013702]⟩,⟨2,0x375c752cdb92edffccac4,0x101001010021,[.raw 2 0x377ddfd 34 0x1330201c33801aa345f2e4b2d012b038624141f14150180140a100a0f280d03ea19]⟩,⟨2,0x11e6489fb93652a64c93c,0x1210110101100,[.raw 2 0x1dd775f 12 0x1340131012e020308013302]⟩,⟨2,0x299966d4c6c0700bab0f8,0x10110101120,[.raw 2 0x3dd775f 30 0x1f5386e35192d02296e2801aa240a210a1f0a1e0a18361402fc17012f02]⟩,⟨2,0x4fe1c6b31bd9c40038fbc,0x1011010200110,[.raw 2 0x1d77fd7 17 0x1937192e012b01273223320a320d013002]⟩,⟨2,0x23cf51622ea2028208290,0x201001010011,[.raw 2 0x3f7ddf5 12 0x1330201340131012e020308]⟩,⟨2,0x20cfd84908cc87a31d4cc,0x100101111020,[.raw 2 0x37dd57f 37 0x1fa3801af3602de3401af3301af300a2b022903271e1f0a1e501d0a190a1003c21b012e02]⟩,⟨2,0xd3e5e9271391807d4070,0x1000100111102,[.raw 2 0x1fdf55f 6 0x12d02012c02]⟩,⟨2,0x5996ee0a7d76e9fe7be38,0x1001120111000,[.raw 2 0x1f5f57f 8 0x136020132020604]⟩,⟨2,0x59781b73969e99c388b88,0x1010010201110,[.raw 2 0x1df7f57 31 0x1380134012e060a3723331e31052d14280a240220021d04150a12020e3217]⟩,⟨2,0x2adebc23ca7c692428998,0x10010101120,[.raw 2 0x3df775f 37 0x13802193707cf2f01962e062b052a062706d2243c1f01dc1d01a01832177812321008e51b]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2003.length) := [(0xa2ebc881f651e8832bce0,3,29),(0x34024f29da81bd18710e18,3,32),(0x2c2e1ab3fe8ccebaf46f4,6,38),(0x3f416efbdbf066de506d90,10,24),(0x1c2c44ce198cb9f902df0,10,31),(0x59bf2a50fd5a78f954ec6,10,43),(0x75db9e74ad8ce281c259e,12,43),(0x6dae7dba9aba516a14518,13,13),(0x18f4053d65c7c10e25a48,13,32),(0x562d97f2b35d3eb2149f0,13,33),(0x5b425e6d373f6450a13a8,13,36),(0x11b040e47d8e2def3ac7c,13,38),(0x8125dca9f3ba8f6b03c38,13,45),(0x161a6ed13a43f19dc7b85c,13,46),(0x29cb4ac2c712f1e06ec7c,13,50),(0x19da8545d6a950d2a6a74,14,50),(0xbf288118bd919cf18e030,14,52),(0x13728b1bec1f541533ad14,15,56),(0xb7ac17128a8baf7e4c078,17,52),(0x180c466b86491cca37d1c4,18,52),(0x3375d47d2e87548db7e20,20,29),(0xbed6a272e6d96afad3b14,20,56),(0x8a294fc0f6bb2c1fdbb48,21,44),(0x2b3daf5e40a6506884290,21,53),(0x12a05c3aa9951dfbcc5b54,21,56),(0xf304c83923d44f78796a8,22,52),(0x19181155eeb8212eaf9e0,22,56),(0x59112c5e3cbff7418fe38,23,25),(0x71c2e85290d92422afbe8,23,36),(0x56bde497fac08bbae995c,23,55),(0x8716b77e70b34f725b798,23,56),(0x8a294fc0f6bb2c1fdbb48,24,55),(0xc9c5fe6660da68733c6c0,25,46),(0x4410edf89cf3df11e6f5c,25,50),(0x2fa40972cee10262be3e8,26,36),(0xae8a57b9d6bf81ebfaea8,26,46),(0x852abfd9b2aa88a14d640,26,56),(0x6821888abbfebdf0f1080,27,52),(0xfe2fab8e3a56db6452a4c,28,52),(0x37d97632b030a9d6257b8,29,29),(0x8530f7777942c60b86ef4,29,40),(0xd8d903f1764251934cf0,30,56),(0x286a3fec0e8cddb24f4428,31,36),(0x1b32fe949647dd36971b20,31,46),(0x225db61ae40b19fd891e4c,31,56),(0xb7202346d6f7537bf7b0,32,38),(0xc91edf773783285aeb178,32,53),(0x512652e4625213a3874b4,32,54),(0x5f56b6fccc8bdcd28a284,33,56),(0xf263e86374eb7b973b36,35,43),(0x1f323c893834b17966c84,36,38),(0x15a658aa7f5432a444250,36,39),(0x1ed38ca6d047d2bc0d0f8,36,41),(0x3cb61b87c11820ff8992,38,43),(0xb4990e6d163dffbee5c0,38,56),(0x144c1ddaaad6bdf2bcb8,39,40),(0x10ed169bc66070038515,39,43),(0x3d782f4c7192e63d2068,39,45),(0x27e3722259ba807d51606,39,46),(0x1b48d92e371c9940689758,40,55),(0xdf9fcccbbd750eb1ac70,41,56),(0x434bf3578aeb0c91939c,42,52),(0x2f1fd0d799a72d854bff,43,43),(0x32f8d3d616e231a74fbd0,43,47),(0xd7b6f7d6c2b1dc703c4a,43,49),(0x1bdd6532ed115f5b2f383,43,52),(0x2bc34e1e54ad915cc2925,43,55),(0x3751f79eebd8f133610cd4,45,52),(0x1c1069bf18b2e8d52d051c,45,53),(0x333e4a40fd72c5124506e8,45,54),(0x296ab3f16bf8fff544da7a,46,54),(0x1a6cf712a32fbbc18d5104,50,50),(0x12731a56a57116a7f772c,56,56)]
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
theorem conclusion : AffineWireTree.Solves t2003 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2003

namespace W113Vega13.C04.N2005
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2005
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2005.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x67ddb415dc7dfa,0x110020000111,[.raw 2 0x35fffd5 8 0x132020136020604]⟩,⟨2,0x60ad93d39f7c4c4,0x110010000112,[.raw 2 0x35f7fd7 10 0x132020134012e012806]⟩,⟨2,0x5ef41cc05ab55038,0x1110010000112,[.raw 2 0x15f7fd7 10 0x1340132012e06012802]⟩,⟨2,0xc779ea8f0eaebd1a,0x210010000111,[.raw 2 0x3df7fd5 8 0x132020134020904]⟩,⟨2,0x11c625c97c2c07e8,0x1011010000211,[.raw 2 0x1d77ff5 11 0x12e021930012b01261907]⟩,⟨2,0x445274686c3a50a4,0x1011010000112,[.raw 2 0x1d77fd7 6 0x12e02013002]⟩,⟨2,0x1ebfcf809cfdb2e8,0x1001120110000,[.raw 2 0x1f5f5ff 10 0x1370201320206020306]⟩,⟨2,0x1ebf28488a397794,0x1001120111000,[.raw 2 0x1f5f57f 8 0x136020132020604]⟩,⟨2,0x586e198f2c5570d0,0x110021000111,[.raw 2 0x35fdfd5 8 0x132020604013602]⟩,⟨2,0x2288ff7be470908,0x110021001111,[.raw 2 0x35fdf55 10 0x1320206020306013702]⟩,⟨2,0x4826a3240d99c1d4,0x1101001010021,[.raw 2 0x177ddfd 10 0x12f0201390135012806]⟩,⟨2,0x2d4c1b66937134f8,0x1210110101100,[.raw 2 0x1dd775f 12 0x1340131012e020308013302]⟩,⟨2,0x1454e82752cd6d04,0x1000100111102,[.raw 2 0x1fdf55f 6 0x12d02012c02]⟩,⟨2,0x6d43043358e6ac04,0x1010010201110,[.raw 2 0x1df7f57 31 0x139020196380196330293311930062b012a7d28461c3c190a18321203c217]⟩,⟨2,0x3641624f15795fac,0x1010010101120,[.raw 2 0x1df775f 23 0x1390219351e33012b021f0c1d02180a1702130a123c13]⟩,⟨2,0xabceff3bc517f54,0x201001010011,[.raw 2 0x3f7ddf5 12 0x1330201340131012e020308]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2005.length) := [(0x1dd2be86a242706858,3,10),(0x4e41a37f0e81cf70,3,25),(0xbd9574e62e3810d0,3,29),(0xc238a349280baff8,3,32),(0x15ad2b6136eef5a7c,3,51),(0x39cc86b0fdc9d4580,4,55),(0x426603f489155e814,6,44),(0x1aacf5af32942c140,10,24),(0xca1c7b0c469a0b50,10,32),(0x58add63a63160b14,10,43),(0x132a689f61f365d0c,12,43),(0x4a72c12c24aeda70,13,13),(0x3e788d33e546a570,13,23),(0xe1e992842cb66610,13,32),(0x1445c4cefcca7c59c,13,46),(0x17a2aca9872178ba,13,50),(0x226222ba8448748,15,43),(0x13a9aba7de0f3e4ec,18,52),(0x204788a20f247ec0,18,56),(0x720ed3a5a988204,20,43),(0x6d2aabd073ebb996,21,50),(0x8aee4aa95845aedc,21,57),(0x58a578eb06ccf46c,22,52),(0x118068d43bcea3d58,23,36),(0x1c400193af0be0e60,23,57),(0x319137d8d00ea3f0,24,55),(0x9b2289a74d45c450,25,46),(0x3dc153a1a1b40ba0,25,57),(0x1243ea3bed6f67218,26,57),(0x126ef9277321b08c,27,57),(0x161462d4b9204da40,29,36),(0xfacdee0bb043eaf4,29,40),(0x4bebd73cbb3ac4ea,29,50),(0x8e5f4a8fcfd0ad1c,31,46),(0x129835c6416887104,31,57),(0x97628f13d9b8620,32,32),(0x6f4e6e28d7d0a08,32,38),(0x258644a59102888,32,43),(0x1db473352fe8c890,32,44),(0x1dd2180e1b18d066c,32,53),(0x6f3d775acb455318,32,57),(0x5ee327a986b10f3c,33,50),(0xc22846c5c39d0304,33,57),(0x222950d0c926788,34,43),(0x2bcc1fd6998de488,35,39),(0x32bac67176d034af0,36,36),(0x7fcd24d04c8e5a4c,36,40),(0xb642c30b3cc5e5a28,36,44),(0x21f2d4fc5ffb0154a,36,50),(0x406b90fd23b8fc6b4,36,54),(0x1a3d12d4e309c3f5c,36,55),(0x282bad7b3f2a5e4,38,43),(0x5ddcb4f6ee860f4,40,44),(0xbd02a7c2b491ecfc,40,53),(0x112aee9d62bb355f8,40,55),(0x4913de64a2937ff,41,50),(0x24a12f42cd35180,43,43),(0x10f779a0935ba544,43,52),(0x2945ecefb3999446,43,53),(0x68fa1194dc1fcc6,43,55),(0xf3acbf29c8d6d4c,43,56),(0x26ce9318146b993d4,44,46),(0xa8bac6b95ed50f1,45,50),(0x4452cf3d61c157b86,45,52),(0x217db1d613e7bf064,45,54),(0x95e1d5de8f1921c8,45,55),(0x2357f474273989393,46,50),(0x1e4e58ff8271110f4,46,51),(0x15c9cd64ed753c5ae,46,53),(0x87d8e7509dcd6b694,46,54),(0x19dd83b4bb6b46180,49,57),(0x1d2ffa896e7a363a8,50,50),(0x19d9c493fd747af81,50,57),(0x30d22342368e9f786,51,51),(0x61d20c5ed222434c,55,55),(0x4c9d5c2af17fb45a,56,56)]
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
theorem conclusion : AffineWireTree.Solves t2005 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2005

namespace W113Vega13.C04.N2007
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2007
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2007.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,30141,0x1110010000112,[.raw 2 0x15f7fd7 8 0x132020c04012802]⟩,⟨2,23882,0x110010000112,[.raw 2 0x35f7fd7 8 0x132020128020c04]⟩,⟨2,0x27906,0x110020000111,[.raw 2 0x35fffd5 8 0x132020136020604]⟩,⟨2,3107,0x110020001111,[.raw 2 0x35fff55 10 0x1320203040137020604]⟩,⟨2,56332,0x210010000111,[.raw 2 0x3df7fd5 8 0x132020134020904]⟩,⟨2,78975,0x100101011201,[.raw 2 0x37ddd7d 21 0x13a01320128061937192e012b01273223320a320d]⟩,⟨2,0x31550,0x1200100111100,[.raw 2 0x1fdf55f 8 0x13a022204012c02]⟩,⟨2,36574,0x101001010021,[.raw 2 0x377ddfd 21 0x133021936192e012b012764243223320a32033211]⟩,⟨2,15339,0x101001011021,[.raw 2 0x377dd7d 21 0x1330203041937192e012b012764243223320a320f]⟩,⟨2,2154,0x1010110100120,[.raw 2 0x1dd77df 21 0x1937192e012b012764243223320a320f0133020304]⟩,⟨2,66379,0x1011010200110,[.raw 2 0x1d77fd7 17 0x1937192e012b01273223320a320d013002]⟩,⟨2,5778,0x1010210100110,[.raw 2 0x1df77d7 21 0x1937192e012b012764243223320a320f0139020304]⟩,⟨2,10418,0x110210000110,[.raw 2 0x35f7fd7 8 0x135020128020c04]⟩,⟨2,19397,0x1110210000110,[.raw 2 0x15f7fd7 8 0x135020c04012802]⟩,⟨2,0x19e9a,0x1012010100110,[.raw 2 0x1df77d7 19 0x1937192e012b01273223320a320d0139020304]⟩,⟨2,31260,0x100101110200,[.raw 2 0x37dd5ff 41 0x1e13a048d39193701fa34048d31322d1a2b012602ac2301be200196191e171e15079d1b012e020304]⟩,⟨2,6802,0x100101210001,[.raw 2 0x37dddfd 23 0x13902240223061936192e012b01273223320a3203320f]⟩,⟨2,8162,0x100101211001,[.raw 2 0x37ddd7d 17 0x130021937192e012b01273223320a320d]⟩,⟨2,68922,0x201001010011,[.raw 2 0x3f7ddf5 10 0x133020131020c020306]⟩,⟨2,66121,0x1201001010011,[.raw 2 0x1f7ddf5 8 0x12f020131020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2007.length) := [(7113,0,0),(14813,0,1),(14799,0,2),(14282,0,3),(13897,0,4),(14157,0,5),(14108,0,6),(14398,0,7),(14330,0,8),(14286,0,9),(14622,0,10),(14230,0,11),(14209,0,12),(7094,1,1),(14126,1,2),(14281,1,3),(14786,1,4),(14148,1,5),(14293,1,6),(14435,1,7),(14166,1,8),(14306,1,9),(14401,1,10),(14019,1,11),(14434,1,12),(7065,2,2),(14276,2,3),(14798,2,4),(14256,2,5),(14185,2,6),(14279,2,7),(14110,2,8),(14272,2,9),(14318,2,10),(14245,2,11),(14334,2,12),(7180,3,3),(14231,3,4),(14346,3,5),(14396,3,6),(14380,3,7),(14393,3,8),(14364,3,9),(0x100d19,3,10),(14420,3,11),(14333,3,12),(0x499d3,3,13),(0x2bfc4,3,16),(0x67770,3,20),(0x583ea,3,25),(0x7599c,3,30),(2264,3,41),(0x151a6c,3,44),(0x6de13,3,49),(7037,4,4),(14368,4,5),(14429,4,6),(14233,4,7),(14380,4,8),(14348,4,9),(14178,4,10),(14073,4,11),(13928,4,12),(7291,5,5),(14149,5,6),(13981,5,7),(14362,5,8),(14336,5,9),(13910,5,10),(14651,5,11),(14524,5,12),(7976,6,6),(14984,6,7),(14337,6,8),(14305,6,9),(14727,6,10),(14058,6,11),(13379,6,12),(0xd4309,6,36),(26393,6,53),(0x1aebb0,6,55),(7518,7,7),(14412,7,8),(14380,7,9),(14832,7,10),(13978,7,11),(14399,7,12),(7323,8,8),(14601,8,9),(14058,8,10),(13943,8,11),(15040,8,12),(7272,9,9),(14011,9,10),(13909,9,11),(15010,9,12),(7532,10,10),(14775,10,11),(14171,10,12),(0x1dc33,10,32),(51164,10,38),(61668,10,43),(0x239469,10,44),(0x2d485,10,50),(0x162acb,10,53),(0xc4f1a,10,54),(0xa019c,10,58),(7918,11,11),(13477,11,12),(7608,12,12),(0x28c61,12,43),(43511,13,44),(3993,22,43),(49981,22,50),(0x8b1e5,23,36),(0xce002,24,36),(94672,25,40),(22682,25,46),(66153,25,57),(28923,31,36),(1179,31,43),(0x1156be,32,36),(1491,32,43),(0x89861,35,45),(0x2a3cec,35,46),(0x11e672,35,49),(0x1e214,35,50),(31277,35,57),(0xe8d8b,35,58),(0x1aaf1,36,40),(37364,36,43),(0x373e10,36,44),(0x20b845,36,46),(0x175f11,36,49),(0x1c6f9c,36,50),(4477,39,43),(15335,39,50),(0x1ef12,40,44),(16669,43,46),(25804,43,49),(28562,43,50),(28282,43,56),(28395,43,58),(0x2f615,44,44),(0x6e179,44,51),(0xe89db,44,57),(0x14195d,44,58),(0x25ab66,45,52),(0x18c8a,46,50),(0x98050,46,54),(0x6b47c,50,50),(0x8c424,52,52),(0x60989,52,57),(0x7029d,52,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(93058,![2,0,0,0,1,-2,0,0,-2,-2,0,2,4]),(83,![22,2,2,0,13,-22,-1,-1,-23,-23,-5,22,40]),(1770,![8,-4,-4,0,2,-1,21,-10,-15,-15,9,35,-40]),(1096,![2,-5,0,0,-4,11,-40,-22,-1,-1,-11,20,17]),(0x20afc,![4,2,-2,0,2,-4,0,-2,1,1,-2,1,-3]),(549,![32,14,3,0,-10,-31,-18,24,-1,-1,29,-13,40]),(492,![5,2,8,0,-4,-9,1,4,-24,-24,25,40,-21])]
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
theorem conclusion : AffineWireTree.Solves t2007 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2007

namespace W113Vega13.C04.N2008
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2008
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2008.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,61991,0x110020000111,[.raw 2 0x35fffd5 8 0x132020136020604]⟩,⟨2,0x277b4,0x110010000112,[.raw 2 0x35f7fd7 8 0x132020128020c04]⟩,⟨2,213,0x1110010000112,[.raw 2 0x15f7fd7 8 0x132020c04012802]⟩,⟨2,83426,0x210010000111,[.raw 2 0x3df7fd5 8 0x132020134020904]⟩,⟨2,46830,0x210010001111,[.raw 2 0x3df7f55 17 0x132020304193a19381934012b0126190b]⟩,⟨2,4507,0x1210010000111,[.raw 2 0x1df7fd5 19 0x132020c04193a19391934012b01263203190d]⟩,⟨2,0x22e02,0x101001010021,[.raw 2 0x377ddfd 21 0x133021936192e012b012764243223320a32033211]⟩,⟨2,0x29649,0x100101211100,[.raw 2 0x37ddd5f 13 0x1930012b01261907013a020c04]⟩,⟨2,53146,0x1210110101100,[.raw 2 0x1dd775f 10 0x131020c020306013302]⟩,⟨2,6697,0x1010110101120,[.raw 2 0x1dd775f 21 0x1936192e012b012764243223320a32033211013302]⟩,⟨2,11007,0x1010110100120,[.raw 2 0x1dd77df 21 0x1937192e012b012764243223320a320f0133020304]⟩,⟨2,57418,0x1001121111000,[.raw 2 0x1f5d57f 8 0x136020604013202]⟩,⟨2,8756,0x1210110100100,[.raw 2 0x1dd77df 10 0x131020c040133020304]⟩,⟨2,30643,0x201001010011,[.raw 2 0x3f7ddf5 10 0x133020131020c020306]⟩,⟨2,10554,0x1201001010011,[.raw 2 0x1f7ddf5 8 0x12f020131020304]⟩,⟨2,13097,0x1011010200110,[.raw 2 0x1d77fd7 17 0x1937192e012b01273223320a320d013002]⟩,⟨2,90229,0x1011010100120,[.raw 2 0x1d777df 21 0x1937192e012b01273223320a320d01330224020306]⟩,⟨2,47037,0x1012010100110,[.raw 2 0x1df77d7 19 0x1937192e012b01273223320a320d0139020304]⟩,⟨2,338,0x1012010101110,[.raw 2 0x1df7757 19 0x1936192e012b01273223320a3203320f013902]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2008.length) := [(6248,0,0),(7929,0,1),(7413,0,2),(8833,0,3),(10639,0,4),(7669,0,5),(8533,0,6),(9840,0,7),(9389,0,8),(8051,0,9),(8629,0,10),(8843,0,11),(10103,0,12),(3956,1,1),(8786,1,2),(9632,1,3),(8658,1,4),(9476,1,5),(9752,1,6),(9789,1,7),(9644,1,8),(9584,1,9),(9642,1,10),(9728,1,11),(9844,1,12),(4915,2,2),(9373,2,3),(8324,2,4),(9334,2,5),(9134,2,6),(9093,2,7),(9182,2,8),(9344,2,9),(9504,2,10),(10060,2,11),(9394,2,12),(4498,3,3),(8629,3,4),(8989,3,5),(8982,3,6),(8984,3,7),(9002,3,8),(8971,3,9),(8983,3,10),(8979,3,11),(8995,3,12),(0x461ef,3,15),(0xf6652,3,16),(0x3491e6,3,35),(0x236bf9,3,36),(65872,3,45),(0x29e8a,3,49),(75719,3,52),(5372,4,4),(8866,4,5),(8596,4,6),(8381,4,7),(8508,4,8),(8820,4,9),(8558,4,10),(8416,4,11),(8596,4,12),(5236,5,5),(9094,5,6),(8541,5,7),(8684,5,8),(9628,5,9),(8986,5,10),(8086,5,11),(8080,5,12),(4382,6,6),(7981,6,7),(9052,6,8),(9748,6,9),(9094,6,10),(9398,6,11),(8532,6,12),(0xb1800,6,52),(0x1a5fc6,6,53),(0x15ddb5,6,55),(4624,7,7),(9625,7,8),(8739,7,9),(8713,7,10),(8885,7,11),(9853,7,12),(4766,8,8),(8746,8,9),(8874,8,10),(8468,8,11),(9286,8,12),(4809,9,9),(9082,9,10),(8380,9,11),(8330,9,12),(4542,10,10),(9318,10,11),(8654,10,12),(0x9e4e4,10,23),(16119,10,43),(0xb6a5b,10,57),(5216,11,11),(8712,11,12),(5391,12,12),(21631,12,43),(41736,13,32),(27718,13,40),(16047,13,57),(47349,14,52),(29810,21,55),(48096,22,54),(48050,22,55),(0x1944c,23,58),(7933,24,58),(0x4c6ec,32,44),(55709,32,52),(0x7fdb8,32,53),(35976,34,43),(0x1c3cca,35,46),(0x19e97a,35,52),(0x12c1a8,35,53),(44248,36,38),(0x1fc41,36,39),(9810,36,44),(0x61cd4,36,49),(0x257fa2,36,50),(0x4659f,36,54),(0x110147,36,58),(611,38,43),(8943,38,52),(286,39,39),(2945,39,43),(36651,39,46),(16136,39,52),(0x1f814,40,55),(79264,40,58),(210,43,43),(3415,43,47),(37500,43,50),(823,43,52),(993,43,53),(67826,43,56),(0x1a446a,45,52),(0xb569e,45,53),(1288,45,54),(0x744e5,45,58),(0x1b5860,46,50),(0x47622,46,52),(0x6df36,46,53),(0xf82f1,46,54),(0xc2cc1,46,58),(0xc7505,52,56),(0x195360,52,57),(0x3806f,54,58),(0xad684,57,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(2262,![2,1,-2,0,4,-1,-3,-3,-1,1,0,0,1]),(37334,![1,2,-3,0,-1,0,2,0,3,3,-2,-4,-1]),(565,![3,4,-1,0,1,-40,38,-20,-4,17,12,37,-9]),(664,![40,3,-4,0,-10,-34,-15,24,21,-23,-4,9,27]),(944,![10,5,-13,0,-6,1,-40,-27,14,14,-3,14,4]),(0x6c51c,![2,1,-2,0,2,-4,2,-1,1,1,0,1,-1]),(342,![14,5,11,0,5,-16,-7,6,-14,-14,-5,9,40]),(2615,![11,1,-17,0,6,7,1,10,15,15,-9,-40,21])]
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
theorem conclusion : AffineWireTree.Solves t2008 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2008

namespace W113Vega13.C04.N2010
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2010
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2010.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x2b735c4fe7342c34638,0x111012000011,[.raw 2 0x3577ff5 13 0x12c021935012b012632241909]⟩,⟨2,0x5daf47f369941750e6c,0x1110010000112,[.raw 2 0x15f7fd7 10 0x1340132012e06012802]⟩,⟨2,0x3daae352cba1fe23a70,0x210010000111,[.raw 2 0x3df7fd5 28 0x1320219354b341933192f032702263222141d14181412320301af17]⟩,⟨2,0x1ec68e2d7ef6955778c,0x1001101111002,[.raw 2 0x1f5d57f 25 0x2335052e142d0528012714240a1d0218081702123c15013202]⟩,⟨2,0xe5d216014b1d2e42fc,0x1201101111000,[.raw 2 0x1f5d57f 28 0x19354b341933192f032702263222141d14181412320301af17013202]⟩,⟨2,0x73457de6927a237af88,0x110001020011,[.raw 2 0x35fdff5 24 0x13602012a0229032614210a1f1e1a66180a140a12029813]⟩,⟨2,0x337a4703b1ebdef77c8,0x201001010011,[.raw 2 0x3f7ddf5 12 0x1330201340131012e020308]⟩,⟨2,0x2655ccba02c985344,0x100101111200,[.raw 2 0x37dd57f 11 0x1930012b01261907012e02]⟩,⟨2,0xc87b583f285a0701a8,0x1001001211001,[.raw 2 0x1f7dd7d 23 0x1350219323231022b02293222141e0a1d0a180a107d13]⟩,⟨2,0xd4ace22dded78934f4,0x1000100111120,[.raw 2 0x1fdf55f 31 0x1e360f351e34052f0a2e052d022b32241e22021d0e180a141e03371b012c02]⟩,⟨2,0x1c37545759335723748,0x2011010000111,[.raw 2 0x3d77fd5 6 0x12e02013402]⟩,⟨2,0xacdb23e84363c01d14,0x1011010000211,[.raw 2 0x1d77ff5 11 0x12e021930012b01261907]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2010.length) := [(0x393d0585a9a400c0108,3,22),(0x2ef3db74c037d85a080,3,31),(0x15e664a13b995d3d9f8,3,39),(0x4b1fc58799f2f3c340,3,42),(0x2faf14c046cf25278a0,12,43),(0xe77abfbe05e974fd950,13,36),(0x25e59ff3b3a00938260,13,46),(0x6e8bc4cdf7058910a64,13,49),(0xdd93a14ad7e8bc243a8,13,53),(0x4bd401cc5f76a9aa858,15,36),(0xf929dc6715c4e2e3048,15,50),(0x16d67a822db33985170,16,49),(0x1adcc587a69cfb803d0,16,50),(0x12ce9149425a5f070c12,16,53),(0xbbc32f254d13d8d0694,18,52),(0x84401d1694c0a1808ce,18,53),(0xdf238c4f5cb51e7b52,19,53),(0x265f2cb6a6803370e550,20,36),(0x8bddb93dbdfded1784,20,39),(0xe0a617adf29493405a8,20,40),(0x1d4f98044a3fa50182e4,20,50),(0xd73ac9b7ce5a199fe7c,20,53),(0x53cff1e220aff4fc6f4,21,44),(0x5c043a201e1f3dbc360,21,54),(0x1a3ddd5c069c8a4830,22,39),(0xe4e39c546ccbbfb86bc,22,54),(0x60d0a3102aa75f051c,23,23),(0x2de9603989c5b90f884,23,24),(0xd63732b9a91c1098c5e,23,44),(0x12ece20a25d2a469f18,24,31),(0xfc8259ffc892ae0c214,24,36),(0x22114df15df1037ad4,24,43),(0x22f2d16a00c5312f560,24,46),(0x34b9f30aad3aecd7b48,24,49),(0x1300f653beff9f7636ec,24,53),(0x713f563e3987554078,25,32),(0x3191ea3c7182d3e020c,25,40),(0xae8b47bacb89a70628c,25,46),(0xb8bfe5c980e1b3a8f0,26,46),(0x2b4c3205aa24f5bdff6,26,53),(0x914c49b486caffb1008,28,34),(0xa8cbc2cd147d0564550,28,52),(0xde632dd240838182be0,28,54),(0xe82a88e0aa582f3c2b8,29,34),(0x64921ff30bf85593888,29,36),(0x91406138c4aba85cec,29,39),(0x3fa62b0eb5536a154f4,29,44),(0xc5c670b9835359b4ed8,29,51),(0x63d513e7f5ba3056134,29,53),(0x152796a0ed989713ad08,30,36),(0x4dd7e485f963d0d1bec,31,36),(0x5651c6e26255b3906fc,31,44),(0x912d17f854a9b70c1b4,31,46),(0x13fadcfe8d6dd85b391c,31,54),(0x9df1625826d8e1fe6c,32,52),(0xa45f71c3f3c7a3e1e4,32,54),(0xa6d2482c3c267e070c0,33,36),(0x20dfe11c1881befcffc,34,39),(0x12119baa65ad543bb70,34,43),(0x14860101bd87f2a5314,36,38),(0x9636d0137b87ca9712,36,41),(0x13a2778a4d6fb23198,38,38),(0x25cec2603dd5f84218,38,43),(0xdc16b2ce11272d5c24,38,44),(0x4edcaa087b9929cd8e,38,46),(0x6e9b8de2fda6f1f96,39,39),(0x1a70ee87e6956ad284,39,43),(0x5089e9e9214441f736,39,52),(0x8ec9a16cfb0a05c2f3,39,53),(0x124a0068db45a3a0710,39,54),(0x3305df014cad02e055,41,53),(0x2aa33b22bc92fb2f46,42,54),(0x5bd56de42cc966d0,43,43),(0x1d9ab4cb8bfff01e24e,43,47),(0x2257b01949e4e487612,43,50),(0x14b80865736f1b87252,43,52),(0x12d0ced96e67f33edd2,44,46),(0x1bad3feeaad3e1dfa14a,45,52),(0x74b4579965afdccdd6e,46,51),(0x242b66e0448527dad180,54,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t2010 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2010

namespace W113Vega13.C04.N2011
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2011
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2011.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x254c6,0x1110010000112,[.raw 2 0x15f7fd7 10 0x1340132012e06012802]⟩,⟨2,35962,0x111012000011,[.raw 2 0x3577ff5 13 0x12c021935012b012632241909]⟩,⟨2,46771,0x1201001010011,[.raw 2 0x1f7ddf5 8 0x12f020131020304]⟩,⟨2,0x40f0c,0x102001010011,[.raw 2 0x37fddf5 8 0x133020136020a04]⟩,⟨2,0x19a2b,0x1002110101100,[.raw 2 0x1fd775f 8 0x136020133020a04]⟩,⟨2,16596,0x1011010000211,[.raw 2 0x1d77ff5 11 0x12e021930012b01261907]⟩,⟨2,49688,0x1000102111100,[.raw 2 0x1fdf55f 13 0x1935012b012632241909012c02]⟩,⟨2,72220,0x112001010011,[.raw 2 0x35fddf5 8 0x133020a04013602]⟩,⟨2,0x2e788,0x110010000112,[.raw 2 0x35f7fd7 19 0x1320205362335192d01270a240c1d0a173c0f]⟩,⟨2,17357,0x100101111200,[.raw 2 0x37dd57f 11 0x1930012b01261907012e02]⟩,⟨2,17426,0x1001101111002,[.raw 2 0x1f5d57f 19 0x5362335192d01270a240c1d0a173c0f013202]⟩,⟨2,22239,0x1001101111200,[.raw 2 0x1f5d57f 25 0x193601af357d2d0c2b05270c2632243c1d321702ac13013202]⟩,⟨2,7625,0x1001001211001,[.raw 2 0x1f7dd7d 23 0x1350219323231022b02293222141e0a1d0a180a107d13]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2011.length) := [(18222,0,0),(36262,0,1),(35476,0,2),(36373,0,3),(35695,0,4),(36511,0,5),(35608,0,6),(35844,0,7),(36539,0,8),(36588,0,9),(36104,0,10),(35964,0,11),(35675,0,12),(18811,1,1),(36010,1,2),(36153,1,3),(34785,1,4),(36339,1,5),(35424,1,6),(35406,1,7),(36379,1,8),(36302,1,9),(35920,1,10),(36146,1,11),(35581,1,12),(18410,2,2),(35913,2,3),(36147,2,4),(35704,2,5),(36670,2,6),(36458,2,7),(35575,2,8),(35423,2,9),(36046,2,10),(36092,2,11),(36533,2,12),(18215,3,3),(35936,3,4),(36269,3,5),(36019,3,6),(36389,3,7),(36297,3,8),(36287,3,9),(36351,3,10),(35483,3,11),(35350,3,12),(0x5f2fb3,3,36),(33027,3,38),(0x2a2a4,3,39),(0x1ab50c,3,46),(1841,3,49),(0x403c37,3,53),(0x1f3efe,3,54),(18566,4,4),(35775,4,5),(36835,4,6),(36727,4,7),(35688,4,8),(35710,4,9),(36110,4,10),(36095,4,11),(36784,4,12),(18225,5,5),(35421,5,6),(35564,5,7),(36402,5,8),(36404,5,9),(36100,5,10),(36139,5,11),(35596,5,12),(18681,6,6),(37488,6,7),(35566,6,8),(35623,6,9),(36388,6,10),(35104,6,11),(36071,6,12),(18985,7,7),(35764,7,8),(35822,7,9),(36694,7,10),(34574,7,11),(35481,7,12),(0x45732,7,36),(0xee88c,7,46),(18243,8,8),(36502,8,9),(36147,8,10),(36005,8,11),(35573,8,12),(18268,9,9),(36143,9,10),(36002,9,11),(35590,9,12),(18194,10,10),(35454,10,11),(35548,10,12),(0x1d591,10,31),(0x181c70,10,40),(26070,10,43),(0x2213ca,10,44),(0x347397,10,46),(0x24fb08,10,49),(0x13ed4f,10,54),(18722,11,11),(36997,11,12),(18634,12,12),(0x30e7a,12,43),(0x379bf,13,49),(0x673d6,13,50),(0x13f42d,13,53),(0x1e61e,15,32),(89221,15,36),(3031,15,50),(41130,16,32),(0x2f237,16,36),(0x62795,16,50),(0x6aa16,16,53),(0x1f856,18,36),(26562,18,43),(0xa59bd,20,36),(0x41223,22,36),(0x8e5c3,23,36),(628,24,39),(0x22ed2,24,46),(0x1d17a,24,53),(20612,25,39),(0x2cd32,25,46),(0x31b1c,25,49),(0x42fbf,25,53),(0x6f4cf,25,54),(0x75fd2,26,36),(0x62083,28,36),(22036,29,29),(0x46829,29,35),(13255,29,43),(0xe7ce5,29,44),(0x1422bd,29,52),(0x73739,31,35),(0x36af1,31,36),(0x27432,32,34),(33532,32,35),(8077,32,43),(0x43f34,32,52),(0x57166,33,50),(0x6ef5f,34,44),(0x3006a6,34,53),(22446,35,39),(0x6ad6d,35,50),(0xd86b2,36,37),(0xc08fe,36,54),(483,38,43),(4473,39,43),(22871,39,52),(13959,43,46),(28824,43,49),(0x1b76c,43,50),(29366,43,54),(0x187e8,47,50),(40086,48,50),(0xadeec,50,50),(0x11b387,50,51),(0x26e2e3,50,52),(0xa19dd,51,53),(0xd3cc8,52,52),(0x195910,52,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(847,![15,19,-20,0,-21,17,-36,-40,15,15,-9,25,-1]),(751,![17,12,-18,23,-18,13,3,22,17,17,17,-34,-40]),(257,![14,40,-36,-29,-16,-36,30,17,14,14,-16,-7,34])]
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
theorem conclusion : AffineWireTree.Solves t2011 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2011

namespace W113Vega13.C04.N2014
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2014
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2014.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x1cd1b,0x210110101100,[.raw 2 0x3dd775f 8 0x131020304012f02]⟩,⟨2,0x2bbe7,0x2010110101100,[.raw 2 0x3dd775f 6 0x13302012f02]⟩,⟨2,0x1d9a7,0x1110010000112,[.raw 2 0x15f7fd7 10 0x1330132012f06012802]⟩,⟨2,34672,0x1011010000211,[.raw 2 0x1d77ff5 11 0x12e021930012b01261907]⟩,⟨2,94248,0x1201001010011,[.raw 2 0x1f7ddf5 8 0x12f020131020304]⟩,⟨2,86210,0x2101001010011,[.raw 2 0x377ddf5 6 0x12f02013302]⟩,⟨2,0x22c8d,0x111011000012,[.raw 2 0x3575ff7 6 0x12c02012d02]⟩,⟨2,0x36aaf,0x110010000112,[.raw 2 0x35f7fd7 10 0x132020133012f012806]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2014.length) := [(9283,0,0),(18328,0,1),(19439,0,2),(18746,0,3),(19424,0,4),(18715,0,5),(18832,0,6),(19465,0,7),(19388,0,8),(19001,0,9),(19538,0,10),(18644,0,11),(18613,0,12),(9156,1,1),(19714,1,2),(18629,1,3),(19431,1,4),(19023,1,5),(18678,1,6),(19867,1,7),(18833,1,8),(18869,1,9),(19371,1,10),(18717,1,11),(19157,1,12),(9318,2,2),(19637,2,3),(18347,2,4),(18953,2,5),(19204,2,6),(18332,2,7),(19183,2,8),(18730,2,9),(19037,2,10),(19524,2,11),(18928,2,12),(9843,3,3),(19386,3,4),(17837,3,5),(0x4649f8,3,6),(18627,3,7),(19286,3,8),(18177,3,9),(20178,3,10),(19943,3,11),(18439,3,12),(0x76364,3,32),(0x2702a5,3,40),(0x22325d,3,45),(0x3c0259,3,51),(0x10350b,3,52),(8954,4,4),(20077,4,5),(18784,4,6),(18573,4,7),(19288,4,8),(19174,4,9),(18613,4,10),(18899,4,11),(18873,4,12),(9827,5,5),(19582,5,6),(19843,5,7),(16910,5,8),(19993,5,9),(17414,5,10),(18290,5,11),(20173,5,12),(9234,6,6),(18928,6,7),(19004,6,8),(18558,6,9),(18850,6,10),(19389,6,11),(19519,6,12),(0x192a49,6,34),(9273,7,7),(18331,7,8),(19453,7,9),(17334,7,10),(19131,7,11),(20202,7,12),(10238,8,8),(18471,8,9),(20327,8,10),(19799,8,11),(18060,8,12),(9766,9,9),(17680,9,10),(18448,9,11),(20175,9,12),(9988,10,10),(20970,10,11),(18756,10,12),(0x1911d,10,50),(9332,11,11),(17051,11,12),(0x1b580,11,43),(9086,12,12),(0x19f02,12,43),(0x2aa56,13,18),(0x6fd9c,13,40),(3080,13,43),(0x53728,13,51),(70176,13,52),(0x5c8a8,13,53),(43662,14,34),(19109,14,43),(9806,15,43),(0x21c37,15,53),(9463,16,32),(0x94cf1,16,40),(20939,16,43),(37571,16,52),(0x381a2,16,53),(59443,17,29),(0x31473,18,34),(0x895c4,18,36),(34445,24,29),(0x1a27a,24,32),(0x12f4dd,24,35),(9362,24,43),(0x25349,24,44),(0x11bb5f,24,51),(0x3ed75,24,52),(0x65f48,24,53),(3427,25,39),(0x46ba5,25,40),(0x58439,25,52),(8642,27,43),(0x3ba91,29,31),(26905,29,38),(2869,29,43),(0x4d9d9,29,48),(0x488e9,29,49),(7375,29,51),(0x79229,29,53),(0x13073d,31,35),(14637,31,43),(0xb1805,32,36),(15029,32,39),(0x58886,32,49),(0x8cfe4,32,50),(0x34432,34,40),(0x2f061d,35,36),(30751,35,38),(0x8e6d1,35,44),(0xcda4c,35,49),(0x14526b,35,50),(0x355a4,36,40),(0x607eae,36,51),(0x1ea663,36,52),(92457,36,53),(941,37,43),(46737,38,53),(26343,43,46),(7732,43,50),(0x220ab8,44,51),(0x7047e,44,52),(0x15df0d,44,53),(0x1e84c,47,47),(0x1b01f,49,53),(0x2f177,50,51),(0x17584e,50,53),(0x10d034,51,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(20996,![2,0,-1,0,-2,0,-2,-2,1,-1,-2,4,3]),(337,![16,5,-6,-2,-24,4,-25,-23,9,-6,-19,40,26]),(2580,![11,-1,-2,-10,-8,-23,-15,-2,40,5,14,-8,-19]),(52687,![0,2,-1,1,0,0,0,0,1,4,-4,-4,2]),(1817,![18,24,-19,3,10,-40,39,-21,-15,12,2,23,-11]),(814,![21,30,-26,20,-21,18,-2,-40,3,-14,-34,27,34]),(842,![12,17,-19,12,-38,24,3,0,19,16,12,-28,-40]),(231,![1,-1,8,30,-4,-36,7,-23,25,-27,40,34,-23])]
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
theorem conclusion : AffineWireTree.Solves t2014 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2014

namespace W113Vega13.C04.N2016
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2016
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2016.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x51f3a,0x110010000112,[.raw 2 0x35f7fd7 10 0x132020133012f012806]⟩,⟨2,87049,0x1110010000112,[.raw 2 0x15f7fd7 10 0x1330132012f06012802]⟩,⟨2,80291,0x210110101100,[.raw 2 0x3dd775f 8 0x131020304012f02]⟩,⟨2,0x4b615,0x2010110101100,[.raw 2 0x3dd775f 6 0x13302012f02]⟩,⟨2,45610,0x1010210101100,[.raw 2 0x1df775f 17 0x13302013601350134022f01280224020d]⟩,⟨2,64057,0x1201001010011,[.raw 2 0x1f7ddf5 8 0x12f020131020304]⟩,⟨2,38644,0x1011010000211,[.raw 2 0x1d77ff5 11 0x12e021930012b01261907]⟩,⟨2,17842,0x210010000111,[.raw 2 0x3df7fd5 12 0x1320201350133012f020308]⟩,⟨2,22076,0x100101111200,[.raw 2 0x37dd57f 11 0x1930012b01261907012e02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2016.length) := [(7915,0,0),(15487,0,1),(15213,0,2),(15732,0,3),(15639,0,4),(15981,0,5),(15720,0,6),(15728,0,7),(15765,0,8),(15881,0,9),(15560,0,10),(15580,0,11),(15864,0,12),(8627,1,1),(16865,1,2),(15240,1,3),(15162,1,4),(15454,1,5),(15093,1,6),(15228,1,7),(15301,1,8),(15522,1,9),(15183,1,10),(15127,1,11),(15362,1,12),(8626,2,2),(15298,2,3),(15672,2,4),(14917,2,5),(15361,2,6),(15601,2,7),(15038,2,8),(15174,2,9),(15479,2,10),(15507,2,11),(15500,2,12),(7915,3,3),(15749,3,4),(15831,3,5),(15824,3,6),(15753,3,7),(15858,3,8),(15777,3,9),(15817,3,10),(15813,3,11),(0x3457fd,3,12),(0x593f8,3,13),(0xd2da9,3,16),(0x6eed9,3,20),(14155,3,22),(0x13d27c,3,25),(37241,3,26),(0x65375,3,31),(1393,3,39),(0xb2fc4,3,46),(0x288dac,3,47),(0x112889,3,54),(8310,4,4),(15465,4,5),(16077,4,6),(16391,4,7),(15311,4,8),(15484,4,9),(15589,4,10),(15227,4,11),(15825,4,12),(8216,5,5),(15594,5,6),(15497,5,7),(16000,5,8),(16117,5,9),(15213,5,10),(15362,5,11),(15986,5,12),(7993,6,6),(16022,6,7),(15739,6,8),(15635,6,9),(16030,6,10),(15710,6,11),(15570,6,12),(0xbee02,6,25),(0x240ff,6,34),(0x4afdc,6,54),(8064,7,7),(15522,7,8),(15537,7,9),(15792,7,10),(15396,7,11),(15565,7,12),(8121,8,8),(15959,8,9),(16111,8,10),(15864,8,11),(15372,8,12),(7968,9,9),(15525,9,10),(15515,9,11),(15677,9,12),(8441,10,10),(16396,10,11),(14895,10,12),(0x116415,10,24),(0x9518b,10,31),(72939,10,38),(27513,10,39),(0x2b156f,10,50),(8690,11,11),(16102,11,12),(8459,12,12),(0x10df2a,12,53),(1865,13,38),(22140,13,43),(0x8b8a6,13,52),(0x34fa2,14,54),(81108,17,35),(17015,17,43),(22571,18,29),(0x5ab6a,18,34),(19972,18,36),(0x1d122d,23,35),(0x70371,24,35),(1854,24,43),(75313,24,44),(0x2e48b,24,51),(0x91a0a,25,51),(0x37295,25,52),(9737,26,43),(0x77302,29,40),(0x5eba6,29,48),(0x2542e,29,51),(365,30,43),(0x4e44c,31,35),(842,32,39),(76398,32,44),(0x6b4d1,32,51),(0xda563,32,54),(687,34,40),(98655,35,38),(3625,35,39),(0x22069,35,43),(0x223004,35,48),(0x2b8fef,35,50),(0x972d3,35,53),(13109,36,39),(0x5ea51,36,40),(0x468d53,36,51),(13481,38,51),(3245,39,45),(0x87e0c,40,51),(0x243649,40,54),(1820,43,43),(33831,43,44),(0x1c510,43,47),(0x1ff92,43,49),(24346,43,50),(1330,43,53),(72585,43,54),(0x26165,44,52),(0x8a85f,45,54),(0xad635,46,54),(0x58c23,47,50),(0x30939,50,50),(0x29f0c9,51,52),(0x1f1030,51,54),(0x42218,52,52),(0xda810,52,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(81427,![0,1,-1,0,-4,2,-2,-3,2,1,0,2,1]),(293,![5,12,-13,0,-40,16,-15,-28,17,12,-1,23,5]),(21239,![0,1,-1,0,-1,1,0,0,2,1,1,-3,-4]),(1307,![3,7,-12,0,-5,8,4,1,17,10,12,-31,-40]),(3006,![10,6,-10,0,6,26,-8,-1,-6,11,-40,-34,22])]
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
theorem conclusion : AffineWireTree.Solves t2016 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2016

namespace W113Vega13.C04.N2017
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2017
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2017.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x27802a72668f89e60550,0x111012000011,[.raw 2 0x3577ff5 15 0x12c021936012b012632243203190b]⟩,⟨2,0x1c246ef1e259de5ae6198,0x111012001011,[.raw 2 0x3577f75 15 0x12c0203041936012b012632241909]⟩,⟨2,0x2cbb679d181e77fe43c08,0x1010210101100,[.raw 2 0x1df775f 14 0x1330201350134012f022402030a]⟩,⟨2,0x639b3fc6d854ba85bb068,0x2101001010011,[.raw 2 0x377ddf5 6 0x12f02013302]⟩,⟨2,0x56333a90e7a7375d72ee8,0x1110010000112,[.raw 2 0x15f7fd7 10 0x1330132012f06012802]⟩,⟨2,0x50696485faf094b81040,0x1110010001112,[.raw 2 0x15f7f57 21 0x1330132012f02030801360135013401280224020b]⟩,⟨2,0x1778b564615294b8d66f0,0x1000102110100,[.raw 2 0x1fdf5df 15 0x1936012b012632241909012c020304]⟩,⟨2,0xe65f7eb7a54aba96ffd8,0x1000102111100,[.raw 2 0x1fdf55f 15 0x1936012b012632243203190b012c02]⟩,⟨2,0x2bafa8b200d95aeb8038,0x110110200110,[.raw 2 0x35d7fd7 25 0x19323231022b02293222141e0a1d0a180a107d130136020304]⟩,⟨2,0x70ed21fd18601a17ba0,0x110110201110,[.raw 2 0x35d7f57 19 0x5320a22041e021d021802100a030f0f013602]⟩,⟨2,0x29c82b231ab03a9b88f78,0x110112000110,[.raw 2 0x35d7fd7 15 0x192c012b0126322419090136020304]⟩,⟨2,0x7709c7f330498a5737b8,0x110112001110,[.raw 2 0x35d7f57 15 0x192c012b012632243203190b013602]⟩,⟨2,0x14216fcb19e05f84dd628,0x1201001011011,[.raw 2 0x1f7dd75 8 0x12f020304013102]⟩,⟨2,0x26048890b4bc0ddddda00,0x101201010011,[.raw 2 0x377ddf5 14 0x1350134012f022402030a013302]⟩,⟨2,0xc04f5806b5a6c57523b8,0x1000100111102,[.raw 2 0x1fdf55f 6 0x12d02012c02]⟩,⟨2,0x1ca6fab0b7e61be8356e0,0x1011010001211,[.raw 2 0x1d77f75 21 0x12e0203041936193519321930022b02263224320f]⟩,⟨2,0x51439193d322dc327c88,0x1010010201111,[.raw 2 0x1df7f55 29 0x1e361e331e32012b6424322302210219161602100a0d6e035519013502]⟩,⟨2,0x3108e7f72f7b40493af0,0x210010000111,[.raw 2 0x3df7fd5 12 0x1320201350133012f020308]⟩,⟨2,0x93ac8ac694c3781c978,0x1210010000111,[.raw 2 0x1df7fd5 12 0x1330132012f060135020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2017.length) := [(0x1f076d3935c88cc92dde0,3,38),(0x12d0fea05d3ad8596ec48,3,39),(0x16306641458d28f4676f0,3,41),(0x6b8428e3c43c01e2ca450,10,31),(0x381870fd2070f4f081a30,13,24),(0x4af3cb3ff97f273eae380,13,31),(0x91bdfd119417625abad8,13,38),(0x6954131d5f9bc559b4778,13,50),(0x7f87837b0565464efa7f8,13,52),(0x8a760d69ef8e6c39f6b08,13,54),(0x12258effe2dd577d4be3c,14,43),(0x2a679a6bee41dea22b8b0,15,32),(0x10d2e284f6e6f6cc71d2c0,15,36),(0x196431c13aee81b464800,15,45),(0x7a9f29ea8f7fff7ddd6e8,15,50),(0x1e46a771635cf4b8d788,15,51),(0x108a3ce4419518b2060ab0,15,54),(0xbaa38eadd605a4527a5e,16,43),(0x96d85b01882091089b290,16,48),(0x6b29c1aeec4c80d0b4c28,16,50),(0x7c7b76b6fe12f40c3372,17,43),(0x57787f9644e7d3a298c0,18,29),(0x7dd2951152ab2bf685540,18,34),(0x5283f33f5e69ec24226a,18,43),(0x1177471254c85ed21fcd10,18,47),(0x12411e6510bd96ffb169b8,19,54),(0x6f01ca84bca902a9a0c90,20,52),(0x115c1830c2de0d5719ed10,22,36),(0x15bdeea57f05105acf520,24,25),(0x15bdeea57f05105acf520,24,29),(0xb0ec773dfa200b6c390,24,38),(0x7379f66d4095c537aa40,24,43),(0x2510a11bfc3ea6150d1ea0,24,51),(0x136f24f94aad3b309d40,24,52),(0x419e4ac842c47bc748c50,24,54),(0x4fc8f71c80ac8f1d3498,25,39),(0x8ae4d9f1521129c90fc80,25,44),(0x5705165b08c7406b04508,25,52),(0x6d06b1d182e28283e0f8,25,53),(0x32b6690c2f42d7bddd2d8,25,54),(0x191184e50fc1919dfa70,26,54),(0x65f2cccd17c457cf6e410,28,36),(0x554403701c97f538ab0b0,29,31),(0x41b1c33e69b4333150b0,29,39),(0x840885e7823b731eef288,29,40),(0x614729a56444af108cc0,29,49),(0xe6158192ca47c8550cef0,29,53),(0xc93ffc7430a89f92be70,31,34),(0x7846c8890f45263003140,31,35),(0x567b92a538599681eae80,32,36),(0x2e89d9a1258d833e3190,32,38),(0x20f01b090e4d972a92b10,32,47),(0xacf427ff912586f6b78e8,32,50),(0x8879a8b67097461b74930,32,53),(0xa2946980cec7bc44972f8,33,50),(0x3d209f91eaea5be5c828,34,39),(0x11eccd29406752d7a8108,35,39),(0x104a3a71287180dc6c618,36,38),(0x1250495b3e1088b2d5210,36,39),(0x23e6615a1f43bbb1c07c0,36,42),(0x1a741392d6f71d84658c0,36,43),(0x6977f7a789768f75d9f,39,43),(0x1db04bbd56e6bec30924,39,53),(0xeae69cb264a82d2aae44,41,50),(0x7f2a572ff9cde962fd90,41,52),(0xed13c7423598fce7ccc0,41,54),(0xbcacffa1869f939c0f,42,43),(0x46c335e29f84e8d746f,43,43),(0x2796043eaf5762d69a79b,43,47),(0x23f73548edfda7a89edb1,43,49),(0x64a46b14c6248c33b3e1,43,51),(0x10cf2131d7b44087e82ac,43,54),(0x14c69d1c7f6210012091a8,52,52)]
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
theorem conclusion : AffineWireTree.Solves t2017 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2017

namespace W113Vega13.C04.N2020
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2020
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2020.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x15f150621bd86bc0008,0x2101001010011,[.raw 2 0x377ddf5 6 0x12f02013302]⟩,⟨2,0x5ea9a54c11aa87cdb8,0x1010110102100,[.raw 2 0x1dd77df 6 0x13302013502]⟩,⟨2,0x160a7451cd97990fa20,0x2010110101100,[.raw 2 0x3dd775f 6 0x13302012f02]⟩,⟨2,0x960309017165ceeb70,0x1110010000112,[.raw 2 0x15f7fd7 10 0x1340132012e06012802]⟩,⟨2,0xa9d527ccb70088fd6c,0x110001000211,[.raw 2 0x35fdff5 24 0x13602012a0229032614210a1f1e1a66180a140a12029813]⟩,⟨2,0x4ec454ebaa8506ca9c,0x101001010211,[.raw 2 0x377ddf5 19 0xa3605350532021d0219041802110a0f013302]⟩,⟨2,0x404f2404fabce8d964,0x210110101100,[.raw 2 0x3dd775f 10 0x1350133013106012f02]⟩,⟨2,0x446ad4d941f6656b08,0x210010000111,[.raw 2 0x3df7fd5 8 0x132020134020904]⟩,⟨2,0x17b87a30b2530b0fbdc,0x110010000112,[.raw 2 0x35f7fd7 10 0x132020134012e012806]⟩,⟨2,0x80b24ba2832c027e18,0x201001011011,[.raw 2 0x3f7dd75 10 0x1350201340131012e06]⟩,⟨2,0x70452765a19eb867a8,0x1000100111102,[.raw 2 0x1fdf55f 6 0x12d02012c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2020.length) := [(0xde64358b99f4804a930,10,24),(0x41471bdad765b063648,10,31),(0x3f6f0438ad1a705bcc,10,38),(0x130bfe38a254f16a228,13,24),(0x13b5850f85a5d74c5c,13,38),(0x28e5466b971d8bac44,13,46),(0xe519c399fdc281de78,13,50),(0x29ccfa08f4d7acadf1c,13,53),(0x6124be851aaa6d49204,13,54),(0xdefbd7f27949dcc18,14,25),(0x2e30c369c4f6584d9a0,14,35),(0x8f6e6a3e1bd443120,15,50),(0xcad1ed10177695432c,16,40),(0x1dd8154e6907697f14,17,43),(0xa9a52d917ab6b988d8,17,53),(0x4fea168e87e5deaf868,18,34),(0x6f052383fb470ffb0,18,35),(0x5772152e1373ee0854,18,43),(0x47dcc59c8d72f72bb78,18,52),(0x242aad8da0bf00f1bdc,18,53),(0x1d49c8e3d628b115888,20,40),(0x6880027823499261ec4,20,51),(0x2aaf073dc6a933c1964,21,53),(0x4e816f3d8419bb67d10,22,36),(0x332d2776f8bbfecb064,22,50),(0x1b5163c71d217c991b8,22,53),(0xab989d69980a5c2680,23,25),(0x579b4ccdf61fb81aaf0,23,35),(0x13330646bdfc56a430,24,24),(0xe480684951d8123e50,24,25),(0xfb1c499ee4325d61c0,24,32),(0x134f2398970dea4420,24,43),(0x6ab83322794e5d8d20,25,25),(0x7a5567a5ffbfb3f7a8,25,35),(0x1387eaed2d138eec8e,25,39),(0xc6f22260a793b60a7c,25,44),(0x1f5ef02f1f5a47f2f04,25,50),(0x2f593d476ec63f980b8,28,36),(0x12cecd4c9616d07bb4c,28,53),(0x5e813787c249fba310,29,29),(0x10f6971d1a0835290,29,31),(0x2259713ce055065b1e,29,39),(0x568dfde2d3172579228,29,40),(0x23a0dd06e844220fae0,29,44),(0x3df80b9ec15d3c93fb8,29,51),(0x103a6935074b6483988,29,54),(0xff5fd1d981ced89e0,30,51),(0x70798593fa54c38f3c,31,51),(0x1a688d433f437f85958,31,54),(0xade4e956e996f00f70,32,32),(0x2961559f911f5f718,32,38),(0x5df84c415eb3307878c,32,50),(0xdb009ad4f679d3ad18,33,50),(0x14ad61a0d09e0685c8,33,53),(0x5a1f161b936a157e1e,35,39),(0x3b5f21e8cdaea59bac,35,42),(0x17f537e77ab8c62014,35,43),(0xb68ab889153e33c44,36,39),(0x2ad2bb08e7cc6d63c8,36,42),(0x1c414e3b8d127d7964,38,53),(0xc4c1f923aea61d53f,39,40),(0x74df9f076d1b807e5,39,43),(0xe726fd34e80447676,39,53),(0xcfc2b129226c6e428,39,54),(0xb8687bb4e96f0168a,41,50),(0x64acae82a0d26e0ae0,41,54),(0x49e1a51993c168736,43,43),(0x23febb8c9946661030,43,49),(0xbe3aaa79a11d906b00,43,50),(0x25c8ea520b059b1d2a,43,52),(0x8e9ec4dd12db89e6e,43,54),(0x151f6c77db8bc739ade,44,45),(0x22cde578fe88f6db084,44,54),(0x3b8c93f6a726a0a1ac0,45,49),(0x1cf42d6c96bcdd9e60c,45,50),(0x21a98a41573bf0b1e44,47,47),(0x5db23480740e3ab274c,48,52),(0x21c26a15cd471a0304c,51,51),(0x4491b476b6506ca950a,52,54),(0x5d9884900004862f86,53,53),(0x1930bb2e073f53fa0b0,54,54)]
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
theorem conclusion : AffineWireTree.Solves t2020 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2020

namespace W113Vega13.C04.N2021
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2021
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2021.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,82574,0x1011010000211,[.raw 2 0x1d77ff5 11 0x12e021930012b01261907]⟩,⟨2,95399,0x110010000112,[.raw 2 0x35f7fd7 10 0x132020134012e012806]⟩,⟨2,60981,0x110020000111,[.raw 2 0x35fffd5 8 0x132020136020604]⟩,⟨2,0x35380,0x210010000111,[.raw 2 0x3df7fd5 8 0x132020134020904]⟩,⟨2,0x53c1f,0x2010110101100,[.raw 2 0x3dd775f 6 0x13302012f02]⟩,⟨2,20205,0x1010110102100,[.raw 2 0x1dd77df 6 0x13302013502]⟩,⟨2,62647,0x101001010211,[.raw 2 0x377ddf5 15 0x1932192f012b19280126190b013302]⟩,⟨2,31796,0x1000100111102,[.raw 2 0x1fdf55f 6 0x12d02012c02]⟩,⟨2,22042,0x1010110100120,[.raw 2 0x1dd77df 11 0x1933012b01291907013502]⟩,⟨2,339,0x1210110100100,[.raw 2 0x1dd77df 10 0x1340131012e06013502]⟩,⟨2,29073,0x1001121111000,[.raw 2 0x1f5d57f 8 0x136020604013202]⟩,⟨2,9683,0x1001101111002,[.raw 2 0x1f5d57f 10 0x134012e012806013202]⟩,⟨2,12720,0x100101111200,[.raw 2 0x37dd57f 11 0x1930012b01261907012e02]⟩,⟨2,11488,0x201001011011,[.raw 2 0x3f7dd75 10 0x1350201340131012e06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2021.length) := [(14726,0,0),(29687,0,1),(29790,0,2),(29805,0,3),(29735,0,4),(29746,0,5),(30018,0,6),(29570,0,7),(29975,0,8),(29607,0,9),(29987,0,10),(30001,0,11),(29494,0,12),(15045,1,1),(30023,1,2),(29648,1,3),(29614,1,4),(29761,1,5),(29631,1,6),(29841,1,7),(29596,1,8),(29802,1,9),(29680,1,10),(29760,1,11),(29939,1,12),(14902,2,2),(29655,2,3),(29765,2,4),(29841,2,5),(29588,2,6),(29936,2,7),(29768,2,8),(29861,2,9),(29787,2,10),(29569,2,11),(29604,2,12),(14896,3,3),(29836,3,4),(29745,3,5),(29775,3,6),(29747,3,7),(29796,3,8),(29748,3,9),(0x19aee6,3,10),(29784,3,11),(29763,3,12),(0x246b60,3,40),(0x315a8,3,44),(0x10f79d,3,50),(14943,4,4),(29767,4,5),(29883,4,6),(29655,4,7),(29804,4,8),(29680,4,9),(29791,4,10),(29850,4,11),(29699,4,12),(14877,5,5),(29762,5,6),(29707,5,7),(29769,5,8),(29678,5,9),(29706,5,10),(29787,5,11),(29867,5,12),(54954,5,43),(14832,6,6),(29884,6,7),(29759,6,8),(29931,6,9),(29651,6,10),(29575,6,11),(29764,6,12),(14826,7,7),(29740,7,8),(29623,7,9),(29825,7,10),(29941,7,11),(29824,7,12),(14785,8,8),(29739,8,9),(29624,8,10),(29854,8,11),(30248,8,12),(14833,9,9),(29805,9,10),(29984,9,11),(29835,9,12),(14814,10,10),(29708,10,11),(30010,10,12),(0x1262b8,10,24),(0x8cb53,10,31),(54401,10,38),(0x162786,10,40),(0xc93c8,10,49),(0x495a64,10,50),(14682,11,11),(29445,11,12),(14374,12,12),(0xd60c0,12,35),(0xbd817,13,53),(0x605ff,14,35),(0x336ca,14,53),(0x622c0,14,54),(15683,15,43),(0x528a1,16,53),(15590,17,43),(0x291ee,18,35),(14257,18,43),(0x39757,18,52),(8121,19,43),(1925,20,43),(89414,20,53),(12183,21,43),(0x1918d8,23,35),(5850,23,43),(32340,23,44),(0x11ecff,24,35),(7325,24,43),(87608,24,52),(0xa1e5c,25,44),(29563,25,46),(0x3b052,25,51),(16047,26,43),(5671,28,52),(0x234d4,28,53),(0x26e08,29,32),(0xc714c,29,40),(0x11aa44,29,51),(16140,30,43),(93919,30,51),(0x1896c,31,35),(33909,32,32),(5605,32,39),(18707,32,43),(0x69a31,32,44),(0x37cab,32,51),(0x54ac3,32,54),(0xbe296,33,51),(92785,33,53),(0x850c4,34,52),(0x49ed5,35,47),(0x30397e,35,50),(0x359373,35,52),(0x117424,36,40),(0x15de72,36,50),(33155,40,44),(0xb9b8a,40,52),(0xc09b5,40,54),(6858,43,45),(0xdbc04,44,45),(0xc544d,44,46),(0x267f4,44,50),(0x1551dc,44,51),(0x1557c2,45,52),(0x139fe6,45,54),(0x1b9d0,46,52),(0x4f04a,46,54),(0x8114a,50,50),(0x3614b0,51,51),(0x1b25a9,51,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x1ea1b,![1,1,-1,0,-4,2,-2,-3,2,1,0,2,0]),(997,![9,-4,9,0,-1,-4,-1,-2,-20,-3,-12,12,40]),(0x26638,![3,1,-1,0,0,1,-3,2,-1,3,-2,-4,0]),(547,![32,5,-7,0,2,6,-30,23,-9,26,-18,-40,0])]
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
theorem conclusion : AffineWireTree.Solves t2021 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2021

namespace W113Vega13.C04.N2023
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2023
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2023.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x212a5,0x1110010000112,[.raw 2 0x15f7fd7 10 0x1340132012e06012802]⟩,⟨2,73088,0x1110010200110,[.raw 2 0x15f7fd7 29 0x1c83619347d324b3101af2f0127042601962332223c1002f715012802]⟩,⟨2,0x29406,0x210010000111,[.raw 2 0x3df7fd5 8 0x132020134020904]⟩,⟨2,91150,0x110010000112,[.raw 2 0x35f7fd7 10 0x132020134012e012806]⟩,⟨2,0x1f42b,0x2010110100100,[.raw 2 0x3dd77df 8 0x13502012f020304]⟩,⟨2,55746,0x2010110101100,[.raw 2 0x3dd775f 6 0x13302012f02]⟩,⟨2,28687,0x210110101100,[.raw 2 0x3dd775f 8 0x131020304012f02]⟩,⟨2,88743,0x2101001010011,[.raw 2 0x377ddf5 6 0x12f02013302]⟩,⟨2,53978,0x1011010000211,[.raw 2 0x1d77ff5 11 0x12e021930012b01261907]⟩,⟨2,2904,0x2101001011011,[.raw 2 0x377dd75 8 0x12f020304013502]⟩,⟨2,73941,0x1000100111102,[.raw 2 0x1fdf55f 6 0x12d02012c02]⟩,⟨2,98909,0x1010010200110,[.raw 2 0x1df7fd7 28 0x136026e30692c042b021e021d2c1c021b041a2a182c12021101e117]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2023.length) := [(19648,0,0),(40990,0,1),(41767,0,2),(40942,0,3),(41551,0,4),(40879,0,5),(41943,0,6),(40667,0,7),(40044,0,8),(41011,0,9),(41812,0,10),(41808,0,11),(40272,0,12),(20298,1,1),(39743,1,2),(41271,1,3),(41201,1,4),(41355,1,5),(41953,1,6),(41007,1,7),(40705,1,8),(42158,1,9),(41364,1,10),(40894,1,11),(41014,1,12),(20105,2,2),(41260,2,3),(40957,2,4),(41263,2,5),(40586,2,6),(41353,2,7),(41704,2,8),(40611,2,9),(41118,2,10),(41586,2,11),(41372,2,12),(20473,3,3),(0xca081,3,4),(40955,3,5),(40937,3,6),(40941,3,7),(40959,3,8),(40950,3,9),(40940,3,10),(40967,3,11),(40968,3,12),(0x8fb36,3,13),(0x66ba7,3,21),(0x60cab,3,23),(0x89e49,3,33),(0xc8706,3,46),(0x4b0ab,3,50),(0xc746c,3,51),(0x84aaa,3,53),(19760,4,4),(41720,4,5),(39993,4,6),(39723,4,7),(41134,4,8),(41426,4,9),(40387,4,10),(41875,4,11),(41514,4,12),(20276,5,5),(41384,5,6),(41718,5,7),(40954,5,8),(40767,5,9),(41036,5,10),(40234,5,11),(40801,5,12),(20289,6,6),(40448,6,7),(40902,6,8),(41993,6,9),(40003,6,10),(40437,6,11),(41603,6,12),(0x57eb5,6,24),(0x1e67e3,6,54),(19792,7,7),(40528,7,8),(41409,7,9),(40706,7,10),(42478,7,11),(41223,7,12),(20638,8,8),(40362,8,9),(42032,8,10),(41738,8,11),(40359,8,12),(21077,9,9),(40689,9,10),(39525,9,11),(40982,9,12),(20411,10,10),(40496,10,11),(41183,10,12),(0x15c7aa,10,24),(0x3e4da,10,36),(24630,10,43),(0x5c66d7,10,50),(20012,11,11),(41213,11,12),(20391,12,12),(92866,13,32),(6508,13,43),(0x5a1db,13,44),(0x20493,13,54),(18990,14,43),(27544,15,43),(39350,16,43),(12558,17,43),(0x6481c,18,52),(53710,23,44),(0xb12dd,23,54),(0x1f17c,24,32),(0xb8869,24,35),(0x1f4e7,24,40),(0x7d843,24,45),(0x770e7,24,46),(0x7b404,24,51),(53200,24,53),(0x2c8b0,25,44),(0x474d0,25,46),(11181,28,36),(0x36963,29,32),(0x85eb7,29,51),(0xa73b9,29,53),(65510,32,36),(640,32,38),(19183,32,43),(0x9f03c,32,44),(0x2a0fd,32,50),(0x9c8c8,32,51),(0x7c744,32,52),(15432,32,54),(0x1b19a,33,44),(0x72e28,34,40),(20164,34,43),(0x13cce2,35,36),(26123,35,43),(0xf0e8e,35,50),(0x22c223,35,52),(0x13f5af,36,40),(0xd30a0,36,46),(0x35def,36,51),(0x24a6a,40,44),(0x352d1,40,50),(1688,43,43),(56587,43,47),(37006,43,53),(0x11a2ae,44,45),(0xe8be7,44,46),(43604,44,50),(0x153075,45,52),(0x45e9a,46,50),(0x97dcd,46,52),(0x200bb,46,54),(0x7b295,47,47),(0x39895,50,50),(0x50c00,50,51),(0x14d1da,50,54),(0x10c4de,51,51),(0x16b0e6,51,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(709,![14,1,-7,0,-40,21,-24,-35,4,15,-13,24,13]),(735,![5,-11,9,0,6,-1,5,19,-35,-7,-40,23,20]),(967,![40,9,-8,0,-2,-6,-20,20,23,-9,-23,-34,15]),(1164,![1,23,-19,0,-2,4,24,-3,-21,40,-9,-22,3])]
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
theorem conclusion : AffineWireTree.Solves t2023 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2023

namespace W113Vega13.C04.N2024
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2024
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2024.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,89575,0x2010110100100,[.raw 2 0x3dd77df 8 0x13502012f020304]⟩,⟨2,0x18c50,0x2010110101100,[.raw 2 0x3dd775f 6 0x13302012f02]⟩,⟨2,34746,0x1010210100100,[.raw 2 0x1df77df 29 0x1350204bf3619340b2b01270a1f01821d141a6e196e1004a60304d815]⟩,⟨2,0x1cda5,0x1010210101100,[.raw 2 0x1df775f 11 0x133021936012b01291907]⟩,⟨2,44486,0x210110100100,[.raw 2 0x3dd77df 8 0x13102012f020304]⟩,⟨2,81171,0x210110101100,[.raw 2 0x3dd775f 8 0x131020304012f02]⟩,⟨2,43085,0x1110010000112,[.raw 2 0x15f7fd7 10 0x1340132012e06012802]⟩,⟨2,68593,0x2101001011011,[.raw 2 0x377dd75 8 0x12f020304013502]⟩,⟨2,33430,0x1011010000211,[.raw 2 0x1d77ff5 11 0x12e021930012b01261907]⟩,⟨2,49179,0x1010210100110,[.raw 2 0x1df77d7 11 0x1933012b01291907013602]⟩,⟨2,0x47514,0x110010000112,[.raw 2 0x35f7fd7 10 0x132020134012e012806]⟩,⟨2,43984,0x1000100111102,[.raw 2 0x1fdf55f 6 0x12d02012c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2024.length) := [(8989,0,0),(18026,0,1),(17890,0,2),(17875,0,3),(18024,0,4),(17965,0,5),(17321,0,6),(17801,0,7),(17386,0,8),(17710,0,9),(17526,0,10),(17399,0,11),(17714,0,12),(9088,1,1),(18068,1,2),(17195,1,3),(17208,1,4),(18036,1,5),(17925,1,6),(17913,1,7),(17851,1,8),(18108,1,9),(17890,1,10),(17605,1,11),(17802,1,12),(9129,2,2),(17187,2,3),(17218,2,4),(17731,2,5),(17949,2,6),(17940,2,7),(17941,2,8),(17714,2,9),(17828,2,10),(18123,2,11),(18049,2,12),(9051,3,3),(18089,3,4),(17927,3,5),(17880,3,6),(17915,3,7),(17891,3,8),(17881,3,9),(17881,3,10),(17910,3,11),(17918,3,12),(0x8276e,3,21),(0x8d1cc,3,23),(0x98de8,3,32),(9131,4,4),(17910,4,5),(17603,4,6),(17724,4,7),(17976,4,8),(17664,4,9),(17948,4,10),(18007,4,11),(17741,4,12),(0x58d912,4,51),(9038,5,5),(17500,5,6),(17868,5,7),(17464,5,8),(18074,5,9),(17674,5,10),(17095,5,11),(17653,5,12),(9131,6,6),(17731,6,7),(17740,6,8),(17883,6,9),(17677,6,10),(17868,6,11),(17844,6,12),(62984,6,24),(9064,7,7),(17175,7,8),(17909,7,9),(17392,7,10),(17435,7,11),(18125,7,12),(0x731c1,7,51),(9191,8,8),(17461,8,9),(18154,8,10),(18043,8,11),(17188,8,12),(9228,9,9),(17806,9,10),(16871,9,11),(17620,9,12),(9072,10,10),(17611,10,11),(17207,10,12),(0x7d5dc,10,24),(0x41a7c0,10,50),(0x1c8574,10,54),(9441,11,11),(17870,11,12),(9168,12,12),(41949,13,32),(0x2c08c,13,54),(37776,15,43),(4762,16,43),(16066,17,43),(0x24b29,18,52),(9801,19,43),(0x7713f,22,52),(0x3efb1,23,35),(0x3f3d8,24,32),(0x29f965,24,35),(0x1dd03,24,45),(0x96f87,24,46),(32716,24,50),(73113,24,51),(0x45548,25,35),(0x46819,25,44),(69987,25,46),(0x4498f,25,53),(673,26,43),(19,28,43),(0x1d645,29,32),(0x22195,29,40),(0x2394b,29,53),(0x4f0b3,29,54),(8331,30,43),(85735,32,32),(0x1119bd,32,44),(0x358a7,32,50),(31736,32,51),(16070,33,43),(0x1246a2,34,36),(0x14d7ea,34,40),(77749,34,43),(0x1fe46e,34,53),(0x36d4de,34,54),(0x308394,35,36),(75975,35,43),(0x3a1aee,35,44),(0x20d46c,35,47),(0x7273e7,35,50),(0x74fb1b,35,52),(0x101bfb,36,40),(0x111a40,36,53),(14041,38,46),(0x73128,40,44),(0x103ccd,40,49),(77727,40,50),(3003,42,43),(10292,43,48),(43778,43,50),(0x59846,44,45),(0x16d15a,44,46),(0x30340,44,50),(0x141b5e,44,51),(0x801d3,44,53),(0xafc48,45,52),(0x1f6e6b,46,50),(0xf25cb,49,51),(0x4e13f,49,53),(87796,50,50),(0x7da02,50,51),(0x11de27,50,54),(0x262a87,51,51),(0x11630c,52,53),(0x1d7b9e,52,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(94309,![1,0,-1,0,-4,2,-2,-3,1,2,-1,2,1]),(485,![3,-6,9,0,-6,-7,8,24,-29,-13,-32,20,40]),(21,![28,-3,-3,0,23,9,-40,-3,-7,-22,-5,2,-4]),(4114,![14,10,-8,0,-5,22,-4,16,-23,29,-6,-40,4])]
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
theorem conclusion : AffineWireTree.Solves t2024 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2024

namespace W113Vega13.C04
open QuadraticCertificate FlatCases
theorem solve2024 : AffineWireTree.Solves t2024 goal := N2024.conclusion
theorem solve2023 : AffineWireTree.Solves t2023 goal := N2023.conclusion
theorem solve2022 : AffineWireTree.Solves t2022 goal := AffineWireTree.combine t2022 l2022 goal solve2023 solve2024
theorem solve2021 : AffineWireTree.Solves t2021 goal := N2021.conclusion
theorem solve2020 : AffineWireTree.Solves t2020 goal := N2020.conclusion
theorem solve2019 : AffineWireTree.Solves t2019 goal := AffineWireTree.combine t2019 l2019 goal solve2020 solve2021
theorem solve2018 : AffineWireTree.Solves t2018 goal := AffineWireTree.combine t2018 l2018 goal solve2019 solve2022
theorem solve2017 : AffineWireTree.Solves t2017 goal := N2017.conclusion
theorem solve2016 : AffineWireTree.Solves t2016 goal := N2016.conclusion
theorem solve2015 : AffineWireTree.Solves t2015 goal := AffineWireTree.combine t2015 l2015 goal solve2016 solve2017
theorem solve2014 : AffineWireTree.Solves t2014 goal := N2014.conclusion
theorem solve2013 : AffineWireTree.Solves t2013 goal := AffineWireTree.combine t2013 l2013 goal solve2014 solve2015
theorem solve2012 : AffineWireTree.Solves t2012 goal := AffineWireTree.combine t2012 l2012 goal solve2013 solve2018
theorem solve2011 : AffineWireTree.Solves t2011 goal := N2011.conclusion
theorem solve2010 : AffineWireTree.Solves t2010 goal := N2010.conclusion
theorem solve2009 : AffineWireTree.Solves t2009 goal := AffineWireTree.combine t2009 l2009 goal solve2010 solve2011
theorem solve2008 : AffineWireTree.Solves t2008 goal := N2008.conclusion
theorem solve2007 : AffineWireTree.Solves t2007 goal := N2007.conclusion
theorem solve2006 : AffineWireTree.Solves t2006 goal := AffineWireTree.combine t2006 l2006 goal solve2007 solve2008
theorem solve2005 : AffineWireTree.Solves t2005 goal := N2005.conclusion
theorem solve2004 : AffineWireTree.Solves t2004 goal := AffineWireTree.combine t2004 l2004 goal solve2005 solve2006
theorem solve2003 : AffineWireTree.Solves t2003 goal := N2003.conclusion
theorem solve2002 : AffineWireTree.Solves t2002 goal := AffineWireTree.combine t2002 l2002 goal solve2003 solve2004
theorem solve2001 : AffineWireTree.Solves t2001 goal := N2001.conclusion
theorem solve2000 : AffineWireTree.Solves t2000 goal := AffineWireTree.combine t2000 l2000 goal solve2001 solve2002
theorem solve1999 : AffineWireTree.Solves t1999 goal := N1999.conclusion
theorem solve1998 : AffineWireTree.Solves t1998 goal := AffineWireTree.combine t1998 l1998 goal solve1999 solve2000
theorem solve1997 : AffineWireTree.Solves t1997 goal := AffineWireTree.combine t1997 l1997 goal solve1998 solve2009
theorem solve1996 : AffineWireTree.Solves t1996 goal := N1996.conclusion
theorem solve1995 : AffineWireTree.Solves t1995 goal := N1995.conclusion
theorem solve1994 : AffineWireTree.Solves t1994 goal := AffineWireTree.combine t1994 l1994 goal solve1995 solve1996
theorem solve1993 : AffineWireTree.Solves t1993 goal := N1993.conclusion
theorem solve1992 : AffineWireTree.Solves t1992 goal := N1992.conclusion
theorem solve1991 : AffineWireTree.Solves t1991 goal := N1991.conclusion
theorem solve1990 : AffineWireTree.Solves t1990 goal := AffineWireTree.combine t1990 l1990 goal solve1991 solve1992
theorem solve1989 : AffineWireTree.Solves t1989 goal := AffineWireTree.combine t1989 l1989 goal solve1990 solve1993
theorem solve1988 : AffineWireTree.Solves t1988 goal := AffineWireTree.combine t1988 l1988 goal solve1989 solve1994
theorem solve1987 : AffineWireTree.Solves t1987 goal := N1987.conclusion
theorem solve1986 : AffineWireTree.Solves t1986 goal := AffineWireTree.combine t1986 l1986 goal solve1987 solve1988
theorem solve1985 : AffineWireTree.Solves t1985 goal := N1985.conclusion
theorem solve1984 : AffineWireTree.Solves t1984 goal := N1984.conclusion
theorem solve1983 : AffineWireTree.Solves t1983 goal := AffineWireTree.combine t1983 l1983 goal solve1984 solve1985
theorem solve1982 : AffineWireTree.Solves t1982 goal := N1982.conclusion
theorem solve1981 : AffineWireTree.Solves t1981 goal := AffineWireTree.combine t1981 l1981 goal solve1982 solve1983
theorem solve1980 : AffineWireTree.Solves t1980 goal := N1980.conclusion
theorem solve1979 : AffineWireTree.Solves t1979 goal := AffineWireTree.combine t1979 l1979 goal solve1980 solve1981
theorem solve1978 : AffineWireTree.Solves t1978 goal := N1978.conclusion
theorem solve1977 : AffineWireTree.Solves t1977 goal := AffineWireTree.combine t1977 l1977 goal solve1978 solve1979
theorem solve1976 : AffineWireTree.Solves t1976 goal := N1976.conclusion
theorem solve1975 : AffineWireTree.Solves t1975 goal := AffineWireTree.combine t1975 l1975 goal solve1976 solve1977
theorem solve1974 : AffineWireTree.Solves t1974 goal := N1974.conclusion
theorem solve1973 : AffineWireTree.Solves t1973 goal := N1973.conclusion
theorem solve1972 : AffineWireTree.Solves t1972 goal := AffineWireTree.combine t1972 l1972 goal solve1973 solve1974
theorem solve1971 : AffineWireTree.Solves t1971 goal := N1971.conclusion
theorem solve1970 : AffineWireTree.Solves t1970 goal := AffineWireTree.combine t1970 l1970 goal solve1971 solve1972
theorem solve1969 : AffineWireTree.Solves t1969 goal := AffineWireTree.combine t1969 l1969 goal solve1970 solve1975
theorem solve1968 : AffineWireTree.Solves t1968 goal := AffineWireTree.combine t1968 l1968 goal solve1969 solve1986
theorem solve1967 : AffineWireTree.Solves t1967 goal := N1967.conclusion
theorem solve1966 : AffineWireTree.Solves t1966 goal := N1966.conclusion
theorem solve1965 : AffineWireTree.Solves t1965 goal := AffineWireTree.combine t1965 l1965 goal solve1966 solve1967
theorem solve1964 : AffineWireTree.Solves t1964 goal := AffineWireTree.combine t1964 l1964 goal solve1965 solve1968
theorem solve1963 : AffineWireTree.Solves t1963 goal := N1963.conclusion
theorem solve1962 : AffineWireTree.Solves t1962 goal := AffineWireTree.combine t1962 l1962 goal solve1963 solve1964
theorem solve1961 : AffineWireTree.Solves t1961 goal := AffineWireTree.combine t1961 l1961 goal solve1962 solve1997
theorem solve1960 : AffineWireTree.Solves t1960 goal := AffineWireTree.combine t1960 l1960 goal solve1961 solve2012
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

theorem solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H3_R1.H1 := by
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
    have v1794 : Valid t1794 x := by
      refine push_valid 38 t1793 ⟨l1793, false⟩ x v1793 ?_
      change 0 ≤ evalLinear l1793 x
      rw [e1793]
      exact hpos 5767 (by decide)
    have e1794 : evalLinear l1794 x = signedMass w 6739 := eval_mask w 6739 l1794 (by decide +kernel)
    have v1795 : Valid t1795 x := by
      refine push_valid 38 t1794 ⟨l1794, false⟩ x v1794 ?_
      change 0 ≤ evalLinear l1794 x
      rw [e1794]
      exact hpos 6739 (by decide)
    have e1795 : evalLinear l1795 x = signedMass w 5766 := eval_mask w 5766 l1795 (by decide +kernel)
    have v1871 : Valid t1871 x := by
      refine push_valid 38 t1795 ⟨negLinear l1795, true⟩ x v1795 ?_
      change 0 < evalLinear (negLinear l1795) x
      rw [evalLinear_neg, e1795]
      exact neg_pos.mpr (hneg 5766 (by decide))
    have e1871 : evalLinear l1871 x = signedMass w 4699 := eval_mask w 4699 l1871 (by decide +kernel)
    have v1959 : Valid t1959 x := by
      refine push_valid 38 t1871 ⟨negLinear l1871, true⟩ x v1871 ?_
      change 0 < evalLinear (negLinear l1871) x
      rw [evalLinear_neg, e1871]
      exact neg_pos.mpr (hneg 4699 (by decide))
    have e1959 : evalLinear l1959 x = signedMass w 3207 := eval_mask w 3207 l1959 (by decide +kernel)
    have v1960 : Valid t1960 x := by
      refine push_valid 38 t1959 ⟨l1959, false⟩ x v1959 ?_
      change 0 ≤ evalLinear l1959 x
      rw [e1959]
      exact hpos 3207 (by decide)
    exact solve1960 x (fun j => hw.nonneg _) (weights_mass w hw) v1960
  obtain ⟨s, h0, hm, he⟩ := hs
  refine ⟨s, h0, hm, ?_⟩
  rw [quadratic_eq_classical] at he
  exact he
end W113Vega13.PhysicalCase

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H3_R1.H1 := W113Vega13.PhysicalCase.solution
