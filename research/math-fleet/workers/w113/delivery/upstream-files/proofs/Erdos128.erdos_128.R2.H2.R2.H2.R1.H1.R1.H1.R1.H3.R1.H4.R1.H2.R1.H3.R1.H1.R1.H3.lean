import OMAReductions.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1_H1_R1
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
def t911 := AffineClosure.negative t643 l643
def l911 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,-1,1]
def t912 := AffineClosure.positive t911 l911
def l912 : Linear 13 := ![1,1,-1,-1,1,-1,1,1,-1,1,-1,1,1]
def t913 := AffineClosure.positive t912 l912
def l913 : Linear 13 := ![1,-1,-1,-1,1,-1,1,1,-1,1,-1,1,1]
def t1059 := AffineClosure.negative t913 l913
def l1059 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t1060 := AffineClosure.positive t1059 l1059
def l1060 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t1061 := AffineClosure.positive t1060 l1060
def l1061 : Linear 13 := ![-1,1,-1,1,1,1,-1,-1,1,-1,-1,1,1]
def t1062 := AffineClosure.positive t1061 l1061
def l1062 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,1,1,1,1,-1]
def t1063 := AffineClosure.positive t1062 l1062
def l1063 : Linear 13 := ![1,1,-1,1,-1,-1,1,1,-1,1,1,-1,1]
def t1064 := AffineClosure.positive t1063 l1063
def l1064 : Linear 13 := ![-1,-1,-1,1,1,1,-1,-1,1,1,-1,-1,1]
def t1065 := AffineClosure.positive t1064 l1064
def t1066 := AffineClosure.negative t1064 l1064
def t1067 := AffineClosure.negative t1063 l1063
def t1068 := AffineClosure.negative t1062 l1062
def l1068 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,-1,-1,-1,1]
def t1069 := AffineClosure.positive t1068 l1068
def l1069 : Linear 13 := ![-1,-1,1,-1,1,1,-1,-1,1,-1,-1,-1,1]
def t1070 := AffineClosure.positive t1069 l1069
def t1071 := AffineClosure.negative t1069 l1069
def t1072 := AffineClosure.negative t1068 l1068
def t1073 := AffineClosure.negative t1061 l1061
def t1074 := AffineClosure.negative t1060 l1060
def l1074 : Linear 13 := ![-1,-1,1,-1,-1,1,-1,1,1,1,-1,1,1]
def t1075 := AffineClosure.positive t1074 l1074
def l1075 : Linear 13 := ![-1,-1,-1,1,1,1,-1,1,-1,1,-1,-1,1]
def t1076 := AffineClosure.positive t1075 l1075
def t1077 := AffineClosure.negative t1075 l1075
def l1077 : Linear 13 := ![1,-1,-1,1,1,1,-1,-1,-1,1,-1,-1,1]
def t1078 := AffineClosure.positive t1077 l1077
def l1078 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,1]
def t1079 := AffineClosure.positive t1078 l1078
def t1080 := AffineClosure.negative t1078 l1078
def l1080 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,-1,1,-1,-1,1]
def t1081 := AffineClosure.positive t1080 l1080
def t1082 := AffineClosure.negative t1080 l1080
def t1083 := AffineClosure.negative t1077 l1077
def l1083 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,1,1,1,-1]
def t1084 := AffineClosure.positive t1083 l1083
def t1085 := AffineClosure.negative t1083 l1083
def l1085 : Linear 13 := ![-1,-1,1,1,-1,-1,1,1,1,-1,1,1,-1]
def t1086 := AffineClosure.positive t1085 l1085
def l1086 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,1,-1,-1,1]
def t1087 := AffineClosure.positive t1086 l1086
def l1087 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,-1,-1,1]
def t1088 := AffineClosure.positive t1087 l1087
def l1088 : Linear 13 := ![-1,-1,-1,1,1,1,-1,-1,1,-1,-1,-1,1]
def t1089 := AffineClosure.positive t1088 l1088
def t1090 := AffineClosure.negative t1088 l1088
def t1091 := AffineClosure.negative t1087 l1087
def t1092 := AffineClosure.negative t1086 l1086
def t1093 := AffineClosure.negative t1085 l1085
def l1093 : Linear 13 := ![1,-1,1,1,1,-1,1,-1,-1,-1,1,-1,-1]
def t1094 := AffineClosure.positive t1093 l1093
def l1094 : Linear 13 := ![-1,-1,-1,1,1,1,-1,-1,1,1,-1,-1,1]
def t1095 := AffineClosure.positive t1094 l1094
def t1096 := AffineClosure.negative t1094 l1094
def t1097 := AffineClosure.negative t1093 l1093
def l1097 : Linear 13 := ![1,1,1,1,-1,-1,1,1,-1,-1,1,1,-1]
def t1098 := AffineClosure.positive t1097 l1097
def l1098 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,-1,1,1,-1]
def t1099 := AffineClosure.positive t1098 l1098
def t1100 := AffineClosure.negative t1098 l1098
def t1101 := AffineClosure.negative t1097 l1097
def t1102 := AffineClosure.negative t1074 l1074
def l1102 : Linear 13 := ![1,-1,-1,-1,1,-1,1,1,1,1,-1,1,1]
def t1103 := AffineClosure.positive t1102 l1102
def l1103 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,1,-1]
def t1104 := AffineClosure.positive t1103 l1103
def t1105 := AffineClosure.negative t1103 l1103
def l1105 : Linear 13 := ![-1,1,1,1,1,-1,1,-1,-1,-1,1,-1,-1]
def t1106 := AffineClosure.positive t1105 l1105
def l1106 : Linear 13 := ![-1,-1,-1,1,1,1,-1,-1,1,1,-1,-1,1]
def t1107 := AffineClosure.positive t1106 l1106
def t1108 := AffineClosure.negative t1106 l1106
def t1109 := AffineClosure.negative t1105 l1105
def l1109 : Linear 13 := ![-1,-1,-1,1,1,1,1,1,-1,1,-1,-1,1]
def t1110 := AffineClosure.positive t1109 l1109
def l1110 : Linear 13 := ![-1,-1,-1,1,1,1,-1,-1,1,1,-1,-1,1]
def t1111 := AffineClosure.positive t1110 l1110
def t1112 := AffineClosure.negative t1110 l1110
def t1113 := AffineClosure.negative t1109 l1109
def l1113 : Linear 13 := ![1,1,1,-1,-1,-1,1,1,-1,-1,1,1,-1]
def t1114 := AffineClosure.positive t1113 l1113
def t1115 := AffineClosure.negative t1113 l1113
def t1116 := AffineClosure.negative t1102 l1102
def l1116 : Linear 13 := ![1,-1,-1,1,1,1,-1,-1,-1,1,-1,-1,1]
def t1117 := AffineClosure.positive t1116 l1116
def t1118 := AffineClosure.negative t1116 l1116
def t1119 := AffineClosure.negative t1059 l1059
def l1119 : Linear 13 := ![-1,-1,1,1,1,1,1,1,-1,1,-1,-1,1]
def t1120 := AffineClosure.positive t1119 l1119
def l1120 : Linear 13 := ![1,1,1,-1,-1,-1,1,1,-1,-1,1,1,-1]
def t1121 := AffineClosure.positive t1120 l1120
def t1122 := AffineClosure.negative t1120 l1120
def t1123 := AffineClosure.negative t1119 l1119
end W113Vega13.C08

namespace W113Vega13.C08.N1065
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1065
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1065.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x8c88f4512f9f8eece33e10,0x2001100111000,[.raw 2 0x3f5f57f 10 0x13802012c020b020606]⟩,⟨2,0xcc27b73878a9b340d24890,0x1001100112000,[.raw 2 0x1f5f5ff 8 0x138020134020604]⟩,⟨2,0x6ac76fe72f15a1e866ffc8,0x110211000111,[.raw 2 0x35f5fd5 23 0x1931192c012b012a32240a200a1f0a1e141b6413013802]⟩,⟨2,0x2ad55986f734d0067af7f0,0x2110010000111,[.raw 2 0x35f7fd5 8 0x12c020b04012d02]⟩,⟨2,0x23a027f83721a4d8b8c680,0x2010010000111,[.raw 2 0x3df7fd5 8 0x12c02012d020b04]⟩,⟨2,0x5411cedfe29b7fbe7c5d78,0x110110201110,[.raw 2 0x35d7f57 24 0x19636192f062b012901fa22781e0a1a3c1003c211012e02]⟩,⟨2,0x586130fd65049de8b74e18,0x110110001112,[.raw 2 0x35d7f57 29 0x2933802de360293341b2b0c2a02841f0a160a12018c1007cf13012e02]⟩,⟨2,0x96df8c36a44e910c5cee90,0x1201011010011,[.raw 2 0x1f75df5 6 0x13102012f02]⟩,⟨2,0x300d2029480ec58f9ede00,0x1001011210011,[.raw 2 0x1f75df5 23 0x1290521051e0a1a2019051705150511050d6913012f02]⟩,⟨2,0xc82b36c994e2f620ea650,0x1021011010011,[.raw 2 0x1f75df5 19 0x537052c0220021d02190218020d0a0f012f02]⟩,⟨2,0x1f71a3083c7a3ef58c0e48,0x1001001210001,[.raw 2 0x1f7ddfd 24 0x12e02019636192f062b012901fa22781e0a1a3c1003c211]⟩,⟨2,0x65435204150960fed73620,0x1101011020011,[.raw 2 0x1775ff5 11 0x131021932012b01261907]⟩,⟨2,0x3b664987bada42620a3230,0x110100201100,[.raw 2 0x35dff5f 23 0x12f0201290521051e0a1a2019051705150511050d6913]⟩,⟨2,0x1b0f81b87e878b55161200,0x10110201110,[.raw 2 0x3dd7f57 8 0x12702012e020b04]⟩,⟨2,0x4676be69ac3b3c8f6c6518,0x210100101100,[.raw 2 0x3ddf75f 6 0x12f02013102]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1065.length) := [(0x15faf18f9f1e7ba272d1d00,13,14),(0x49b56f5d29be3533f7c62,13,43),(0x8ff64436908def9eaecbc8,13,44),(0x76e0409aa7a5d56cdada88,13,56),(0x661a42e29fadf60c78c530,14,29),(0xd70ea0a54a3f78164021a0,14,32),(0xc897cb474fde6643027e70,14,49),(0x3c883174def0728be9562a8,14,51),(0x11e3354cc5a9691cdb783d8,14,53),(0x59463186a11321534021c8,15,44),(0x4cea91ba337c2acd377708,15,50),(0x4955d04c73782ad146f98,16,43),(0x2d8eb3f0b6e34ef03e82eb0,16,52),(0xaabd261d8146055edb82c0,17,29),(0x7e522da2a18211c0ce9910,17,32),(0xf5bb2123ee2ae9805a17b0,17,35),(0x1280390688bcc1df0c39d90,17,50),(0x12dd05cdad8180981e7caa0,17,53),(0x76b4c6e2e352c8e4a3c60,18,25),(0x184559f9ddbd4a17eb0958,18,53),(0x334406f5b27ad71fede8a,20,43),(0x423ef67371a4a2af06358,21,51),(0xda3dfe5bdb7d404aebf220,22,44),(0x2df7546400d90e38179000,22,51),(0x4d980dc2cb25488ca49f18,23,55),(0x5c1d27bcc51d05ef094180,24,29),(0x19229237b15bd6aa110f970,24,51),(0x33e7a71de602b447420d50,25,25),(0x69d9bfd18fed968b2fe530,25,26),(0xa4a450be23a01016cdaef0,25,27),(0x7aa993f9fd715d3a1b8538,25,46),(0xcceedb6201681eef01bd20,25,55),(0x5280a70f9a74e6a80c260,25,56),(0x1a05a68db1105510d478d8,26,44),(0xd8659076bfd99993d38b8,26,50),(0x62d512dea61d974e61c60,26,51),(0x1d3ea4aa374431023605c0,27,29),(0x4864c550d5d6c7c0a27a40,27,32),(0x1f78aeeeecb77a9804b838,27,50),(0x6e59138c7f14df1f81570,28,44),(0x52d296be008bca0c5d4a80,29,29),(0xb5990edbbd83fe486858,29,42),(0xcd81945cfa776f886b30,29,43),(0x2bc9d1a67df08d252678a0,30,31),(0x2d4d7e3329931278288e8,30,47),(0xad493bc6f67b9098adfa40,30,55),(0x26500b0c093590b6b95e20,31,32),(0x10da8207f86b6ddf871d8,31,40),(0x8898e0e3a7e4b78482a7e0,31,55),(0x6eb4d05cdf0c58775bd860,32,32),(0x21c80a8f8abd9c0f2fd2e0,32,33),(0x155f6d105bd60e714187278,32,47),(0xc6e0ce56edc1408614c60,33,43),(0x58859ffc2f91ebe99941f0,33,50),(0x2d8e583d974141e9d4f0788,33,52),(0x2640dc01c61845403b013,38,43),(0x2a194f0d4e079057aabae0,38,50),(0x17fca29f5176d20666afd4,38,54),(0x1937f739c312c48ab70e20,38,55),(0x7904f80486fadfa60c3cf8,38,56),(0x39b0340b39ce541712695,40,43),(0x5d153540b47b077ee86f,41,43),(0x3bafcff8c4d53b2a0c22f0,41,50),(0x272da690c2acc3053c6004,41,52),(0x5fe8b882b17837026bf1c,42,50),(0xc1aa95d182ae6a47f97ac,42,54),(0x17e991d47578a3afa80ecd,43,45),(0x255d9e06558ba4a334afa8,43,48),(0xeaf6c781c3829d583c593,43,55),(0x2b9f9c3b45d49c0db6d2b,43,56),(0x3d67d8a3a3a61530d0cf130,44,54),(0x192c85a3c794852937269c0,46,49),(0x6e3669bbe71712aa236c04,48,52),(0x4c20462c3eb8e17ec01cc4,53,53),(0x11acedc9a1f95bc6bf7240,53,55),(0x117ef72f51b37d5dbab48b0,53,56),(0x685814ca34332da2a50268,55,55)]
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
theorem conclusion : AffineWireTree.Solves t1065 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1065

namespace W113Vega13.C08.N1066
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1066
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1066.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x1d37569512080f8ec01ab4,0x1000100111200,[.raw 2 0x1fdf57f 10 0x1300201380136012e06]⟩,⟨2,0xcf2f2c44a8bcecc9de1e4,0x1001100111200,[.raw 2 0x1f5f57f 10 0x1360130012e06013802]⟩,⟨2,0xc2cf9a52615964b624644,0x110012000111,[.raw 2 0x35f7fd5 6 0x13802012d02]⟩,⟨2,0x92d15dea379b073b34c08,0x2110010000111,[.raw 2 0x35f7fd5 8 0x12c020b04012d02]⟩,⟨2,0x58e65beb9a75f4819eacc,0x110110001112,[.raw 2 0x35d7f57 38 0x3f43602933502ac3401e12f01e12c182b0c2a022801fa1f141846171e140a1208e51b012e02]⟩,⟨2,0x13f29038974f59c572d5d8,0x110110201110,[.raw 2 0x35d7f57 24 0x19636192f062b012901fa22781e0a1a3c1003c211012e02]⟩,⟨2,0x7cc4d2f93a8443ccff9b0,0x2010010000111,[.raw 2 0x3df7fd5 8 0x12c02012d020b04]⟩,⟨2,0x82a8c5eef159048757ce0,0x1001011210011,[.raw 2 0x1f75df5 23 0x1290521051e0a1a2019051705150511050d6913012f02]⟩,⟨2,0x718b086593fa8e5e28934,0x110110201100,[.raw 2 0x35d7f5f 10 0x12f020704012e020104]⟩,⟨2,0x64746cd841a0cea4bf464,0x1201011010011,[.raw 2 0x1f75df5 6 0x13102012f02]⟩,⟨2,0x8909c4dc003283210fcc,0x1101011020011,[.raw 2 0x1775ff5 11 0x131021932012b01261907]⟩,⟨2,0x3c454c7c47512f5ddb2d0,0x120100101100,[.raw 2 0x37df75f 19 0x12f020537052c0220021d02190218020d0a0f]⟩,⟨2,0x9caaa80781a2276778da8,0x1021011010011,[.raw 2 0x1f75df5 19 0x537052c0220021d02190218020d0a0f012f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1066.length) := [(0x53e77d2ab7842797bf0ae4,13,44),(0x3d7a86239dae481f0e1978,13,48),(0x124af6dbbc07cf5b42e190,13,53),(0x2e75decd12b43f96f1bc0,14,29),(0x210c46814e1fde87240e0,14,35),(0xda34adee7ee1ad50224ac,14,49),(0x1d53afad487bc117b25ca4,14,52),(0xf52371e81f3669995aa0c,14,53),(0x41a8787a5d4da5101b6588,14,54),(0x5b9488e1ec71dfe2f95d0,15,29),(0x463d2306524e30156a1c0,15,47),(0xee55847708c3f78c462a4,16,50),(0x6c67eaf36c4325bfcbad44,16,52),(0x4e24e2afabe7268cb87e0,17,17),(0x838995c920af7ede882b8,17,29),(0x434eb8589430c17a0ca0,17,35),(0x15f5330bc168f21e561d80,17,45),(0x52f80bd8c895805272cd0,17,49),(0x17768a64f8db33cd192a38,17,53),(0x11aae0859423feefa8db30,18,35),(0x178d45e90edbe0a564f64c,22,54),(0xec3af55416761cf6e280e,23,55),(0x12b63d67f5ddff88bacf10,24,25),(0x345b1b1ce8bc931aee498,24,43),(0x3f5c96bc9433df80a0f3e0,24,50),(0x1e23a2fbd6a537c84c1380,24,51),(0xf413d44b984f4ca2f0100,25,27),(0x87dfb959757292982f14c,25,46),(0x342634c773d72d34e02204,25,55),(0xb0d0fba4a94a3ad72ed92,26,55),(0x6e21654b1764062a41a78,28,45),(0x7f584272e3fc0c60be404,28,55),(0x621b123d8f40819c01f80,29,29),(0xbcd59b3d2a9a2d8d8db40,29,31),(0x212adb2d6ceba4ee77390,29,33),(0x99f5a264c3f12b9bb8e8,29,38),(0x69560d59831aeab1e384,29,43),(0x3320f5fed2fe0a4ed310e0,29,53),(0x1ef612dea186faba1809b4,29,54),(0x1af4533cddf50c59b6cab0,30,46),(0x7ac4c6136acdf9966822c,30,47),(0xdf6d1d08aff9c0c0d7ea4,30,50),(0x14e8589170a8b83ab1324c,30,55),(0x2bf50f3564c933454be1bc,31,47),(0x325c281bf9adaa5d758ccc,31,50),(0x3c29869989a440c281ee6,31,55),(0xb0dd4f08f39f191645fa8,31,56),(0x10b950ae540eb3113da0,32,44),(0x2cd832bd923ea16aabdd2c,32,48),(0x28f1ea2e40b882a333c820,33,52),(0x598cf7ff2774c81455ef0,35,42),(0x373aa1482ca521752160b0,35,44),(0x729f0e1e224ccf3be3a8c,38,47),(0x3ae8c9373d70c996b20d4,38,51),(0x56ef6b530f1a8ccddde7c,38,54),(0x4a283ec6ac6a3c0264d12,38,55),(0x7c57716d6afbf14132ac,40,43),(0x56342b8e932277c992a0,40,52),(0x34718694996687da92414,40,54),(0x2be97fc8652b7addb51fd,40,55),(0x2975238b71cf1e6d17d9e,41,47),(0x53f70a866b54b6a950e14,41,50),(0x491c82646cd122a328f0,42,54),(0x1162276b991cdda546a0,43,43),(0x68c3ebef19fec8af9356,43,44),(0x5845fe2e4d91d5f8d3e1e,43,45),(0x36ea74b3f57368b5c1086,43,47),(0x104848d47e86072928bd6,43,50),(0x1ad334e07361eedd79e24,43,53),(0x2d6fcbd6dd2476a15d8be,43,55),(0x10bb25442d6cae9a89a450,44,50),(0x93058303a8884cfe285942,44,51),(0x500228ddcd957ae80a12ec,45,51),(0x89d9b19648de9f6d913612,46,49),(0x28774a61fc5968ee0eeffe,47,53),(0x45458efd1467f206871366,49,55),(0xa2993d4a25f603af272d82,51,53),(0x402e74d906a707d530beb,52,55),(0x2fdeaa28b010efc78c3562,53,53)]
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
theorem conclusion : AffineWireTree.Solves t1066 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1066

namespace W113Vega13.C08.N1067
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1067
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1067.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x2de7b,0x1000100110200,[.raw 2 0x1fdf5ff 16 0x137012d012c0601360134012e020608]⟩,⟨2,50501,0x2001101111000,[.raw 2 0x3f5d57f 10 0x12d020131012f012c06]⟩,⟨2,63805,0x100100111200,[.raw 2 0x37df57f 16 0x1370134012d060136012e012c020608]⟩,⟨2,64166,0x1001100110200,[.raw 2 0x1f5f5ff 16 0x1370136012e012d012c0a0134020604]⟩,⟨2,0x26261,0x2110010000111,[.raw 2 0x35f7fd5 10 0x131012f012c06012d02]⟩,⟨2,24339,0x110010001112,[.raw 2 0x35f7f57 11 0x13402192d012b012a1907]⟩,⟨2,41621,0x110110201100,[.raw 2 0x35d7f5f 10 0x12f020704012e020104]⟩,⟨2,39211,0x1010010000211,[.raw 2 0x1df7ff5 16 0x12c02013701360134012e012d02060c]⟩,⟨2,8638,0x110110001112,[.raw 2 0x35d7f57 38 0x3f43602933502ac3401e12f01e12c182b0c2a022801fa1f141846171e140a1208e51b012e02]⟩,⟨2,0x24434,0x110110201110,[.raw 2 0x35d7f57 24 0x19636192f062b012901fa22781e0a1a3c1003c211012e02]⟩,⟨2,9192,0x1001011210011,[.raw 2 0x1f75df5 26 0x12901260a210a1e141a40190a170a150a130a0d01d215012f02]⟩,⟨2,92528,0x1201011010011,[.raw 2 0x1f75df5 6 0x13102012f02]⟩,⟨2,0x1ba1f,0x210100101100,[.raw 2 0x3ddf75f 6 0x12f02013102]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1067.length) := [(23544,0,0),(47018,0,1),(47127,0,2),(47108,0,3),(47231,0,4),(47266,0,5),(47252,0,6),(47403,0,7),(47341,0,8),(47210,0,9),(47093,0,10),(46887,0,11),(47053,0,12),(23578,1,1),(47187,1,2),(47242,1,3),(47361,1,4),(47082,1,5),(47236,1,6),(46741,1,7),(47123,1,8),(47052,1,9),(47049,1,10),(47435,1,11),(47431,1,12),(23601,2,2),(47273,2,3),(47335,2,4),(47014,2,5),(47135,2,6),(46882,2,7),(47137,2,8),(47047,2,9),(47140,2,10),(47396,2,11),(47297,2,12),(23652,3,3),(46970,3,4),(46951,3,5),(47404,3,6),(47111,3,7),(47254,3,8),(46928,3,9),(47317,3,10),(47291,3,11),(47212,3,12),(39859,3,40),(0x48489,3,53),(23582,4,4),(47684,4,5),(46409,4,6),(47189,4,7),(46598,4,8),(47695,4,9),(46742,4,10),(46974,4,11),(47191,4,12),(23534,5,5),(46606,5,6),(47288,5,7),(47220,5,8),(47140,5,9),(47185,5,10),(46969,5,11),(46897,5,12),(24311,6,6),(47233,6,7),(47659,6,8),(46538,6,9),(47657,6,10),(47349,6,11),(47273,6,12),(0x99bfd,6,47),(0x61f48,6,54),(23910,7,7),(47485,7,8),(47199,7,9),(47408,7,10),(46672,7,11),(46583,7,12),(0x8bcb5,7,44),(0xbbc9d,7,46),(0x7b814,7,50),(23633,8,8),(47167,8,9),(47378,8,10),(47066,8,11),(46945,8,12),(23598,9,9),(47151,9,10),(47069,9,11),(47025,9,12),(23686,10,10),(47146,10,11),(47142,10,12),(23828,11,11),(47678,11,12),(23792,12,12),(0x8ec09,13,44),(56408,13,45),(66713,13,53),(0xb5854,13,54),(0xbcefc,13,55),(1901,14,40),(0x5c79c,14,54),(76236,24,24),(2911,24,43),(0x7d5f3,24,50),(1612,25,43),(0x5a29f,25,45),(82875,25,46),(0x4bc23,25,50),(0x249c8,27,50),(36289,29,29),(33093,29,31),(0x88bcd,29,36),(52097,29,37),(806,29,42),(0x638c0,29,47),(0x510a0,29,53),(0x19d0d,30,50),(0x2db03,31,50),(0x25e52,31,52),(0x57378,32,47),(55844,32,53),(0x2e0eb4,35,44),(0x1099ff,35,45),(0x2c755,35,54),(0xecc9b,36,46),(0x1ae09b,36,50),(0xfe190,36,51),(0x29f80,36,52),(30959,37,45),(0x34427,37,50),(0x109df0,37,52),(29768,38,44),(27485,38,45),(31831,38,54),(2192,40,43),(15512,40,44),(44021,40,45),(4513,40,54),(7141,42,50),(25526,43,44),(65391,44,51),(0x10bf9e,44,52),(0x6f213,44,53),(1828,44,54),(57700,44,55),(5942,45,45),(0x4c0c4,45,51),(95653,45,54),(0x18ae74,45,55),(0xe86d0,46,54),(0x91636,47,50),(0x229e73,47,52),(0x624b3,47,53),(0xcec00,47,55),(0x4a24b,48,53),(0xfdf7f,50,54),(0x9b17c,50,55),(0x66217,51,53),(0x2851b,51,55),(0x13ad2f,52,53),(0xdeb18,52,54),(0xb0396,55,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(838,![14,-20,-15,-3,-6,9,9,40,19,2,12,-31,-32]),(855,![9,6,4,7,-40,31,10,4,-26,29,-10,3,2]),(1223,![0,3,2,9,-20,-14,40,-3,11,-16,10,7,6])]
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
theorem conclusion : AffineWireTree.Solves t1067 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1067

namespace W113Vega13.C08.N1070
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1070
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1070.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,55707,0x2001101111000,[.raw 2 0x3f5d57f 8 0x12d02012c020b04]⟩,⟨2,0x3a282,0x1000100110200,[.raw 2 0x1fdf5ff 10 0x1380201340209020606]⟩,⟨2,87514,0x1001100110200,[.raw 2 0x1f5f5ff 10 0x1380209040134020604]⟩,⟨2,11395,0x2101101111000,[.raw 2 0x375d57f 8 0x12d020b04012c02]⟩,⟨2,81992,0x2110010000111,[.raw 2 0x35f7fd5 8 0x12c020b04012d02]⟩,⟨2,25074,0x1001101112000,[.raw 2 0x1f5d5ff 6 0x12d02013402]⟩,⟨2,66818,0x110110001112,[.raw 2 0x35d7f57 23 0x5350a34052f052c021f021d021b021802170f13012e02]⟩,⟨2,0x1a555,0x1000010121100,[.raw 2 0x1ff775f 23 0x1370201290a21201d051c051b051a05140511050d6913]⟩,⟨2,0x26e65,0x110110201110,[.raw 2 0x35d7f57 17 0x5340a22041e021d021802100f0d012e02]⟩,⟨2,10960,0x1101001210001,[.raw 2 0x177ddfd 8 0x12e020b04012702]⟩,⟨2,67410,0x1101011010021,[.raw 2 0x1775dfd 6 0x13102013202]⟩,⟨2,78298,0x210100101100,[.raw 2 0x3ddf75f 6 0x12f02013102]⟩,⟨2,9427,0x110010001112,[.raw 2 0x35f7f57 11 0x13402192d012b012a1907]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1070.length) := [(14637,0,0),(30248,0,1),(29957,0,2),(29720,0,3),(29703,0,4),(29407,0,5),(29605,0,6),(29336,0,7),(29557,0,8),(29305,0,9),(29793,0,10),(29969,0,11),(29790,0,12),(14683,1,1),(29077,1,2),(29164,1,3),(30575,1,4),(29829,1,5),(29357,1,6),(29334,1,7),(29987,1,8),(29427,1,9),(29719,1,10),(29107,1,11),(29252,1,12),(14606,2,2),(29087,2,3),(30410,2,4),(29472,2,5),(28780,2,6),(30087,2,7),(29717,2,8),(30337,2,9),(30346,2,10),(29090,2,11),(29855,2,12),(15424,3,3),(29846,3,4),(29256,3,5),(29845,3,6),(29880,3,7),(29708,3,8),(29328,3,9),(29979,3,10),(30269,3,11),(30199,3,12),(0x24159,3,27),(0x3a003,3,37),(14560,4,4),(29846,4,5),(30228,4,6),(29163,4,7),(29598,4,8),(28962,4,9),(28984,4,10),(29714,4,11),(29135,4,12),(14918,5,5),(29416,5,6),(29605,5,7),(29863,5,8),(29691,5,9),(30066,5,10),(29518,5,11),(29699,5,12),(14533,6,6),(29695,6,7),(29940,6,8),(29328,6,9),(30596,6,10),(29686,6,11),(30055,6,12),(15227,7,7),(29428,7,8),(30752,7,9),(29827,7,10),(30065,7,11),(30326,7,12),(0x25016c,7,45),(0x831b4,7,50),(14861,8,8),(29374,8,9),(29464,8,10),(29824,8,11),(29646,8,12),(15659,9,9),(30050,9,10),(29612,9,11),(30236,9,12),(0x245e3,9,37),(14387,10,10),(30016,10,11),(29623,10,12),(14862,11,11),(29901,11,12),(0x63ce9,11,47),(14940,12,12),(0x2b452,13,44),(46988,13,56),(32289,14,37),(0x45ade,14,53),(85384,15,47),(10023,16,47),(0x1e355,17,47),(0x1a14e,18,47),(0x42deb,20,52),(0x35ca6,24,29),(0x48362,24,35),(1830,24,40),(8071,24,43),(0x4f1f5,24,45),(0x81b12,24,50),(0x610f9,24,54),(0xff82e,24,55),(15634,25,50),(0x278c6,25,54),(0x30f5e,26,47),(0x59e70,27,50),(337,27,52),(0x22fee,27,55),(0x19b35,28,47),(0x22b7e,29,29),(0x3999d,29,36),(0x2fa79,29,37),(3420,29,40),(0x7910f,29,44),(0x105eff,29,53),(0x20c9a,29,55),(0x51df5,29,56),(0x28b82,30,47),(0x31853,31,47),(0x22b28,31,52),(0x53413,33,47),(0x1e9e9d,35,44),(0xf0178,35,53),(0x4b579,36,50),(0x87c8e,36,55),(0x115c6d,37,50),(0x7e4a0,37,51),(0xa68e3,37,52),(23350,38,44),(1062,40,43),(133,40,45),(4864,40,56),(5031,42,50),(3712,42,52),(25851,42,55),(2282,43,45),(0x4463a,44,51),(0x1a32ed,44,52),(0x25d4d,44,53),(0x157644,44,55),(0x57890,45,54),(0x505b4,46,53),(50804,47,47),(0x852c8,47,52),(0xe9d67,47,53),(0x59d2d,50,53),(0xbc4b9,51,53),(0xeb3b5,52,53),(84769,53,53),(0x18ef31,53,55),(0x29c30,53,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(301,![7,11,29,9,-24,13,35,-4,-8,2,-40,11,-11]),(606,![40,-27,-15,8,-18,12,5,25,18,0,1,-37,-33]),(24204,![4,2,-2,1,-1,2,-4,-3,-2,2,-1,1,1]),(876,![7,-20,-9,40,-1,-19,9,13,-6,0,2,22,18]),(2893,![6,6,-18,10,15,2,9,-25,10,-40,-6,4,-11]),(0x1d14a,![0,4,2,2,-2,-1,-2,2,-1,-3,1,-1,0])]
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
theorem conclusion : AffineWireTree.Solves t1070 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1070

namespace W113Vega13.C08.N1071
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1071
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1071.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0x37830b428df700ad4141ba,0x111011020011,[.raw 2 0x3575ff5 23 0xa381937053405250a230c1d041b0219020d1913013002]⟩,⟨2,0x56b4bcc25d966d93133830,0x1000100121100,[.raw 2 0x1fdf75f 23 0x130020a381937053405250a230c1d041b0219020d1913]⟩,⟨2,0x7d1422fed227c049196e8,0x1001010121100,[.raw 2 0x1f7775f 35 0x1330201963601963501962c062b012902ac240a213c203c1f3c1e01f01d3c0d068719]⟩,⟨2,0x8acf2c6c0835d3d7a3937e,0x1000010121100,[.raw 2 0x1ff775f 23 0x1370201290a21201d051c051b051a05140511050d6913]⟩,⟨2,0x1c3368233a50e2c31838bc,0x2001101111000,[.raw 2 0x3f5d57f 8 0x12d02012c020b04]⟩,⟨2,0x4eee7e84b315d175a2fb2,0x2101101111000,[.raw 2 0x375d57f 8 0x12d020b04012c02]⟩,⟨2,0x4a529ee3d02fe6158fc526,0x2010010000111,[.raw 2 0x3df7fd5 8 0x12c02012d020b04]⟩,⟨2,0x3f1cb1f0d0bce0e379f16c,0x2110010000111,[.raw 2 0x35f7fd5 8 0x12c020b04012d02]⟩,⟨2,0x23701a06a371468084f078,0x110110001112,[.raw 2 0x35d7f57 33 0x64380196354b347d2f7d2c062b0128461f051d411b37180f14051202de1b012e02]⟩,⟨2,0xf24676c0f6aa85877e580,0x110110201110,[.raw 2 0x35d7f57 17 0x5340a22041e021d021802100f0d012e02]⟩,⟨2,0x14395533ffae60b8f1a570,0x1101011020011,[.raw 2 0x1775ff5 11 0x131021932012b01261907]⟩,⟨2,0xf1cddc59eb6f5462cbe64,0x1101011010021,[.raw 2 0x1775dfd 6 0x13102013202]⟩,⟨2,0x25bf4ec8840f3090eb3110,0x121101111000,[.raw 2 0x375d57f 35 0x2de387d357d337d3203c22f01e12d042b1826322001be1d3c1c018c1906d219012c02]⟩,⟨2,0x3302c4ba47b3d602351a78,0x1101001210001,[.raw 2 0x177ddfd 8 0x12e020b04012702]⟩,⟨2,0x299e2325d297825bafb308,0x1020100110100,[.raw 2 0x1fdf5df 34 0x64370196363235193364321930642f01af2c032a07266e1d32180a0e01e11b013802]⟩,⟨2,0x3b116ddb4523107d29212,0x121011001011,[.raw 2 0x3775f75 34 0x1380264370196363235193364321930642f01af2c032a07266e1d32180a0e01e11b]⟩,⟨2,0x395daae962368128275d0e,0x110100201100,[.raw 2 0x35dff5f 23 0x12f0201290521051e0a1a2019051705150511050d6913]⟩,⟨2,0x2a17d6d5e8c6cfc2340c8,0x110110201100,[.raw 2 0x35d7f5f 10 0x12f020704012e020104]⟩,⟨2,0x1948117e8a4089bddeeb00,0x120100101100,[.raw 2 0x37df75f 29 0x12f027d384b377d2d01fa2c022b07261421501d46191414140d02ac17]⟩,⟨2,0x2dce0dfcd85c2f1b29ffc4,0x110010002111,[.raw 2 0x35f7fd5 6 0x13402012d02]⟩,⟨2,0xb89adae8f07543149e15e,0x1021011010011,[.raw 2 0x1f75df5 29 0x7d384b377d2d01fa2c022b07261421501d46191414140d02ac17012f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1071.length) := [(0xe52bf3cc10a0841f978f76,13,44),(0x2c363debbe234e4079be80,13,53),(0x14bdd2f18eefa986d6e076,14,44),(0x36150e9f1e71a2c629c48e,14,53),(0x3be9eb1e2e1ee541d05bf4,14,55),(0x1345b48e1d9e2796420fb66,15,44),(0x573708c49069d3d8d86b64,15,47),(0x11b800cc358e7c37c6725e,16,44),(0x10e2ea43b2a0f96fafdbd52,16,47),(0x14426d9540e127523948796,16,52),(0x69dfd8594588b8233b3164,17,17),(0x65fd04421b6e0c4800f17c,17,53),(0x4f5c1887c90227e860300c,17,55),(0xf0a4536bcc3c260ddd7c2e,19,53),(0x499ca57e6913b68ffc20c0,20,25),(0x39c6667b9ee0d194f91e66,20,39),(0x2996c904e0437bd466c1d0,20,50),(0x913d014e39afb6f63654fc,20,52),(0x1b4f7d25d89baa99783910,21,24),(0x3758aa6da53ace2bb6fcca,22,53),(0x5b5abbc3b36e36083fc4c0,22,56),(0x34a9d05513181ce98e2b84,23,24),(0x6cd4d1da3870283a158fd0,24,24),(0x52b3367027c013aae7a890,24,25),(0x9beb1d0396d62f7b38c38,24,30),(0x12de6e3b3ab290d13d73e,24,38),(0x161c1965f1b7ebcffa17794,24,39),(0x7c22e3a0530159ee17328,24,40),(0xf3b6455ce5ec98e01e5b84,24,54),(0x3c48b78c330b8de3b1e144,25,25),(0x91a534bb6ddd87790d08a4,26,44),(0x3b72e9afed535a269db5e4,27,45),(0xa3146c0ada05ece8b030ae,27,50),(0x5a38b19bc33931eaa40cc4,27,54),(0x4ebfcc9bdf4f5c0a771f1c,29,29),(0x8641a36c973fc8aa11e7a,29,40),(0x4b01b95c361cf42f9cefc,29,41),(0x11716b9bc3a1b60549dff4,29,53),(0xb4604a0315ba5dd06da19a,30,45),(0x25fa3f1cdc85d73146f38e,30,50),(0x4010abc179a5445d6ad78,31,51),(0x1ebb8b2aa275fe91dde9d2,31,55),(0xd060d8cb938f7a6071c2e8,31,56),(0x54f13ff1969d43a8ae8fac,32,47),(0xa267f34ab0a995f673da0a,32,53),(0x7b81827acedff1c08a80a8,33,47),(0x21860174befd62581e0430,33,52),(0x2d6f80c07f63638e752a8a,33,55),(0x2286daf3016a6b94a89b56,33,56),(0xd4f2628dfc7b293ac9688,36,43),(0x336ce8f44f0a37d7598f9,37,43),(0x1f466205acfbaaf8c904a,38,48),(0xcda6cddee002d39fc09b4,38,50),(0x1dff5f04c6bb05fb66969,38,52),(0x87f998e232f954f4eb6be,38,54),(0x3794230ac34d515920f21,38,55),(0xe5b713acb53901be0873,40,43),(0x9476a22f2e221f0980f66,40,56),(0x2ce6eec181eb7b57173e6,41,47),(0x18b9d9040c530b0061f04d,41,50),(0xc67f9ed65df715a7482b0,41,54),(0x288ae47dbf0695c47b141d,41,56),(0x9458208ff75facf7e3b8c,42,47),(0x70fa669de56849bbae18d,42,50),(0x17f34924cbcfeaf1152dd1,42,54),(0x17212600481d23628b828,43,44),(0xff53b38d5f4723b232bd9,43,45),(0x233dd9cdc6f943eb05ee91,43,47),(0x2da16122849383a6ee075c,43,53),(0x2a8a24d3afabfacc71d223,43,54),(0x2d84177087a25bff882237,43,56)]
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
theorem conclusion : AffineWireTree.Solves t1071 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1071

namespace W113Vega13.C08.N1072
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1072
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1072.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,14138,0x2101011010011,[.raw 2 0x3775df5 10 0x13102012f012d012c06]⟩,⟨2,11618,0x1101011010021,[.raw 2 0x1775dfd 6 0x13102013202]⟩,⟨2,0x3b96b,0x1000200111100,[.raw 2 0x1fff55f 8 0x130020137020704]⟩,⟨2,49564,0x1201011010011,[.raw 2 0x1f75df5 6 0x13102012f02]⟩,⟨2,58562,0x2110010000111,[.raw 2 0x35f7fd5 10 0x131012f012c06012d02]⟩,⟨2,42470,0x1001011210011,[.raw 2 0x1f75df5 26 0x12901260a210a1e141a40190a170a150a130a0d01d215012f02]⟩,⟨2,81427,0x110110201110,[.raw 2 0x35d7f57 17 0x5340a22041e021d021802100f0d012e02]⟩,⟨2,32473,0x111211000011,[.raw 2 0x3575ff5 8 0x137020704013002]⟩,⟨2,3662,0x110110001112,[.raw 2 0x35d7f57 25 0x14371934012b0a1f011d011b0918011401120a103215012e02]⟩,⟨2,76333,0x2001101111000,[.raw 2 0x3f5d57f 10 0x12d020131012f012c06]⟩,⟨2,40617,0x110101020011,[.raw 2 0x35ddff5 35 0x1963601963501962c062b012902ac240a213c203c1f3c1e01f01d3c0d068719013302]⟩,⟨2,51842,0x110100201100,[.raw 2 0x35dff5f 26 0x12f02012901260a210a1e141a40190a170a150a130a0d01d215]⟩,⟨2,0x256b9,0x210100101100,[.raw 2 0x3ddf75f 6 0x12f02013102]⟩,⟨2,67181,0x110010002111,[.raw 2 0x35f7fd5 6 0x13402012d02]⟩,⟨2,17382,0x110010001112,[.raw 2 0x35f7f57 11 0x13402192d012b012a1907]⟩,⟨2,55383,0x1001101110002,[.raw 2 0x1f5d5ff 11 0x192d012b012a1907013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1072.length) := [(1061,0,0),(2302,0,1),(2316,0,2),(2446,0,3),(2636,0,4),(2348,0,5),(2394,0,6),(2248,0,7),(2378,0,8),(2325,0,9),(2531,0,10),(3208,0,11),(2888,0,12),(1317,1,1),(2590,1,2),(2464,1,3),(2336,1,4),(2470,1,5),(2116,1,6),(2030,1,7),(2246,1,8),(2607,1,9),(2317,1,10),(3058,1,11),(2994,1,12),(0x98098,1,55),(1266,2,2),(2462,2,3),(2366,2,4),(2345,2,5),(2354,2,6),(2237,2,7),(2372,2,8),(2399,2,9),(2487,2,10),(2626,2,11),(2704,2,12),(1219,3,3),(2386,3,4),(2407,3,5),(2428,3,6),(2431,3,7),(2400,3,8),(2441,3,9),(2441,3,10),(2408,3,11),(2444,3,12),(1121,4,4),(2474,4,5),(2620,4,6),(2775,4,7),(2649,4,8),(2485,4,9),(2563,4,10),(1514,4,11),(2013,4,12),(1187,5,5),(2262,5,6),(2156,5,7),(2150,5,8),(2449,5,9),(2487,5,10),(3142,5,11),(3191,5,12),(1337,6,6),(2834,6,7),(2630,6,8),(2099,6,9),(2697,6,10),(1948,6,11),(1998,6,12),(0x183e66,6,55),(1407,7,7),(2629,7,8),(1842,7,9),(2907,7,10),(2132,7,11),(2207,7,12),(1246,8,8),(2198,8,9),(2669,8,10),(2332,8,11),(2285,8,12),(1095,9,9),(2476,9,10),(2919,9,11),(3344,9,12),(1115,10,10),(2045,10,11),(1333,10,12),(638,11,11),(2284,11,12),(915,12,12),(61147,13,24),(0x33eb1,13,45),(0x9d8ea,13,52),(12399,13,53),(0x57c39,13,55),(52896,14,50),(0x56059,15,52),(87833,16,51),(0x242ff,17,47),(33680,19,52),(15944,20,24),(18921,20,52),(63778,21,52),(72556,22,52),(67861,23,45),(4722,23,52),(0x10b52a,24,35),(0x44a25,24,37),(0x1099b2,24,45),(18483,25,55),(0x1fb80,26,52),(0x26901,28,52),(3103,29,31),(69774,29,36),(0x19fa5,29,37),(0x25833,29,47),(0x4da2c,29,55),(63460,30,52),(0xa860c,30,55),(74760,31,45),(44312,31,47),(0x5504f,31,50),(0x50f76,31,51),(10796,31,52),(0x92fd8,32,45),(47596,32,55),(55064,33,45),(0x42738,33,52),(1854,35,53),(28696,37,43),(0x135dde,37,50),(807,40,43),(361,40,53),(10784,43,44),(19279,43,45),(29617,43,53),(46709,43,55),(41193,44,48),(0x4cbfb,44,50),(0x16875d,44,51),(0x667ba,44,53),(0x3a7aa,44,54),(44718,45,45),(0x11af50,45,49),(0xb70f6,45,54),(0xdba74,47,47),(0x6eeeb,47,48),(0x71c8b,47,53),(0x2ba0d,47,54),(0x1b6ea,49,55),(0x8e062,50,53),(0x73181,51,53),(0xcf078,51,55),(56012,53,53),(0x2a1bf,53,54),(0x19b01,54,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(80,![12,-13,-17,0,-13,26,12,35,7,-1,-1,-25,-40]),(30043,![2,-3,-3,0,4,-4,-2,2,4,-3,3,-3,-1]),(1870,![16,4,2,0,-14,18,2,15,7,14,-15,-35,-40]),(144,![19,12,-3,-3,-26,6,-12,-17,-6,-10,19,-40,36]),(719,![10,-15,5,-5,-8,-20,2,20,-8,40,6,0,14]),(45848,![4,-1,-2,0,0,1,-2,0,0,0,-1,-2,-1]),(572,![8,21,3,0,-19,18,-25,-30,-17,16,-14,23,40])]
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
theorem conclusion : AffineWireTree.Solves t1072 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1072

namespace W113Vega13.C08.N1073
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1073
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1073.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x532f9,0x1000100111200,[.raw 2 0x1fdf57f 12 0x13002013501320131020b08]⟩,⟨2,22118,0x10110201110,[.raw 2 0x3dd7f57 8 0x12702012e020b04]⟩,⟨2,0x1955c,0x110110201100,[.raw 2 0x35d7f5f 12 0x12f02070401320131012e06]⟩,⟨2,0x2d633,0x110110201110,[.raw 2 0x35d7f57 17 0x5340a22041e021d021802100f0d012e02]⟩,⟨2,5598,0x111011000211,[.raw 2 0x3575ff5 12 0x13501320131020b08013002]⟩,⟨2,13908,0x1101001210001,[.raw 2 0x177ddfd 8 0x12e020b04012702]⟩,⟨2,21336,0x2101011010011,[.raw 2 0x3775df5 10 0x13102012f012d012c06]⟩,⟨2,55839,0x1201011010011,[.raw 2 0x1f75df5 6 0x13102012f02]⟩,⟨2,47390,0x1101011010021,[.raw 2 0x1775dfd 6 0x13102013202]⟩,⟨2,81527,0x110010001112,[.raw 2 0x35f7f57 11 0x13402192d012b012a1907]⟩,⟨2,32740,0x110010002111,[.raw 2 0x35f7fd5 6 0x13402012d02]⟩,⟨2,89135,0x2110010000111,[.raw 2 0x35f7fd5 8 0x12c020b04012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1073.length) := [(98,0,0),(2137,0,1),(2016,0,2),(1356,0,3),(521,0,4),(1125,0,5),(2325,0,6),(1356,0,7),(1694,0,8),(1918,0,9),(1937,0,10),(1894,0,11),(1708,0,12),(534,1,1),(1229,1,2),(1393,1,3),(1817,1,4),(1615,1,5),(1087,1,6),(1387,1,7),(1334,1,8),(993,1,9),(1023,1,10),(932,1,11),(927,1,12),(668,2,2),(1412,2,3),(1178,2,4),(1808,2,5),(1485,2,6),(1578,2,7),(1228,2,8),(1828,2,9),(1012,2,10),(1003,2,11),(761,2,12),(726,3,3),(1410,3,4),(1466,3,5),(1431,3,6),(1414,3,7),(1462,3,8),(1446,3,9),(1396,3,10),(1397,3,11),(1439,3,12),(72136,3,13),(0x2ec5c,3,38),(1535,3,40),(65606,3,43),(0x5cd0b,3,49),(461,4,4),(833,4,5),(1472,4,6),(1567,4,7),(1555,4,8),(1696,4,9),(2929,4,10),(1601,4,11),(2767,4,12),(897,5,5),(1940,5,6),(1358,5,7),(1392,5,8),(1904,5,9),(1060,5,10),(1798,5,11),(1073,5,12),(731,6,6),(1599,6,7),(1124,6,8),(1764,6,9),(303,6,10),(1103,6,11),(289,6,12),(639,7,7),(1507,7,8),(1071,7,9),(1182,7,10),(1471,7,11),(1275,7,12),(0x3b327f,7,44),(742,8,8),(1296,8,9),(1539,8,10),(779,8,11),(1369,8,12),(0x2d146,8,29),(405,9,9),(28,9,10),(1951,9,11),(411,9,12),(632,10,10),(1102,10,11),(1606,10,12),(1299,11,11),(1747,11,12),(0x412a2,11,29),(0x126d02,11,44),(1133,12,12),(38335,13,20),(0x22353,13,24),(0x21ec2,13,52),(12339,14,50),(0x77e30,14,52),(38651,15,29),(0x4a72f,15,45),(0x26e76,16,29),(0x3229f,16,47),(0xb151e,16,50),(0x9e821,16,51),(0xd74f1,16,52),(0x2c1df,16,53),(3225,17,29),(49655,19,29),(21029,20,32),(0x2847b,20,35),(0x3c833,20,53),(0x1bebb,22,52),(0x3fe1c,23,45),(0x58b24,24,35),(16534,24,43),(0x90a78,24,45),(38693,24,46),(0x5d35c,24,50),(0x2337b,24,53),(71024,25,44),(0x26e86,25,45),(68064,27,29),(0x48883,27,45),(0x8e0e0,28,52),(35718,29,29),(11752,29,30),(94963,29,31),(0xb3973,29,36),(45904,29,37),(0xce93c,29,47),(65132,30,44),(0x47592,30,45),(0x639a9,31,47),(96633,31,50),(96326,31,52),(46979,32,45),(0x34e1b,33,52),(0x5339c6,35,36),(0x1fef7,36,46),(0xc2d43,36,47),(0x85efe,36,51),(51398,36,53),(0x4a72f,37,50),(36636,38,47),(3915,40,46),(5178,40,53),(85350,43,45),(0xb9cad,44,49),(0x11ba47,45,49),(94946,46,49),(0x16538c,47,48),(0x2c251,47,49),(0xd2d1e,49,50)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(352,![27,-23,-3,0,29,4,-8,-13,-5,-40,-29,10,-11]),(48027,![1,0,1,0,-4,2,3,0,-1,3,-2,0,-3]),(552,![11,1,14,0,-40,22,35,4,-9,34,-22,-1,-34]),(510,![29,-31,-22,0,2,2,-1,16,2,-17,11,-40,-25]),(199,![24,-32,-13,0,15,-8,10,7,-21,1,-20,40,9]),(1439,![4,-1,2,0,-40,10,30,4,-8,27,8,-1,-3]),(2623,![8,1,-1,0,-1,-9,1,8,8,-4,6,-40,-13]),(30018,![4,-2,-2,0,1,1,-2,1,-1,1,-1,-3,-2]),(629,![40,-15,-19,0,10,9,-19,12,-13,12,-11,-25,-16]),(369,![17,-24,0,0,28,-9,-19,-28,-1,-40,-9,23,20])]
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
theorem conclusion : AffineWireTree.Solves t1073 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1073

namespace W113Vega13.C08.N1076
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1076
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1076.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 23 → CachedRows.Data := ![⟨2,0x35d3057deef2e446f8637e,0x2110010000111,[.raw 2 0x35f7fd5 10 0x131012f012c06012d02]⟩,⟨2,0x5c257efe698e6bf9afbf2,0x1001010121000,[.raw 2 0x1f7777f 17 0x136020535052c04210220021d02190a0d]⟩,⟨2,0x100b247bf4d0600dc17d1cc,0x1001010211000,[.raw 2 0x1f77d7f 23 0x136021932192f192e022b022a0a21141e0a130a0e4b13]⟩,⟨2,0x7bfe885d42bd2d38f1ce60,0x1000100121100,[.raw 2 0x1fdf75f 26 0x130027d36052b0220341e321d021c041b041a300e080d018c15]⟩,⟨2,0x8da10da9dde747258586d6,0x2010010000111,[.raw 2 0x3df7fd5 10 0x12c020131012f012d06]⟩,⟨2,0x28feee4e39d5f16bd7c848,0x1020010000111,[.raw 2 0x1ff7fd5 30 0x12c02553619321e2f1e2d01260c20161e221d201c0a110c0e0a0d01a519]⟩,⟨2,0x660fbad1181361c715076,0x1001001210001,[.raw 2 0x1f7ddfd 25 0x12e02193614321431192f012b0c1e021d0a1b021a0c103715]⟩,⟨2,0xf806a7e1f5746c5a952b8,0x2001101110000,[.raw 2 0x3f5d5ff 12 0x134020131012f012c020308]⟩,⟨2,0x423fa5fbc0c51959d5fdec,0x1001001110002,[.raw 2 0x1f7d5ff 29 0x12e021936193514321431192f192c012b161f0c1d021a021032033719]⟩,⟨2,0x3234d604e755dcc1f27ff2,0x1101001210001,[.raw 2 0x177ddfd 10 0x131012f012e06012702]⟩,⟨2,0xf80c9aa85f3d0f649f260,0x110110001112,[.raw 2 0x35d7f57 29 0x1936193514321431192f192c012b161f0c1d021a021032033719012e02]⟩,⟨2,0x2b474ab4b246d8bddc64cc,0x1001001210011,[.raw 2 0x1f7ddf5 29 0x1320131012e064b361935642f192c022b01290126141f141e0a1b7d15]⟩,⟨2,0x5e334993c96d243c845fc,0x110110201100,[.raw 2 0x35d7f5f 29 0x4b361935642f192c022b01290126141f141e0a1b7d1501320131012e06]⟩,⟨2,0x2c0fa98773261931841ba6,0x10110201110,[.raw 2 0x3dd7f57 10 0x127020131012f012e06]⟩,⟨2,0x1ceb8874e2529c5cbc4688,0x110101201100,[.raw 2 0x35ddf5f 34 0x12f0206044b36193514321431322c012b64220a1f161d0c1a20190a130210019b1b]⟩,⟨2,0x2f907344d55d468a29e5c,0x111011200011,[.raw 2 0x3575ff5 17 0x5360a2f021f021d0419020e050d013002]⟩,⟨2,0x4475e25148b2483909c616,0x1020010101100,[.raw 2 0x1ff775f 32 0x136012f012c020608012901261421401d0a1c0a1b0a1a0a140a130a0d01d215]⟩,⟨2,0x1a424e1735c647ab69041e,0x110121000111,[.raw 2 0x35ddfd5 23 0x1931192c012b012a32240a200a1f0a1e141b6413013602]⟩,⟨2,0x2b22d05516451939926b4a,0x121101110000,[.raw 2 0x375d5ff 29 0x143605350a340a2f052c0a2514230a200e1d041b02192817012c020304]⟩,⟨2,0xff76003e7d74b4a1d00,0x110101201110,[.raw 2 0x35ddf57 17 0x1320131012f0206081936012b012a1907]⟩,⟨2,0x45722b5172f647e5656cea,0x1000100211100,[.raw 2 0x1fdfd5f 17 0x1300205360a2f021f021d0419020e050d]⟩,⟨2,0xbd6ac113227d78a3e0098,0x1101011020011,[.raw 2 0x1775ff5 11 0x131021932012b01261907]⟩,⟨2,0x4f35dcebe147239171ed2,0x1021011010001,[.raw 2 0x1f75dfd 31 0x7d363234192f322e4b2c012b01260a20281f1e1d140e4b1701320131012f06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1076.length) := [(0x3735b4eac64174b6f0bf2e,3,41),(0x35d61d18a025fe5df279bc,9,38),(0xb22a38e41c5ef9bd02a4c8,13,14),(0x36fe6ecbc8c99ed01bdfc,13,26),(0x16e5e9076566b4085e0e80,13,43),(0x3f044474c5143bef283f38,14,15),(0x57bb7d96eed5f399e2380c,14,16),(0x4cedac30a11eebbce416a8,14,31),(0x4199400d904538c5ea04b0,14,33),(0x11cf12a59ffce0f0cca968,14,41),(0x6255a8f45e45a5f5676ae,14,43),(0x2da127327deff8156c348e,15,47),(0x74598d8a7483a92912f88,16,16),(0x5ad146e1cceae980189b08,16,26),(0x563928afefb675c5aff354,16,33),(0x760c14f0e76133ec94fde,16,43),(0xa7b9b07b9f1a5e090153d4,17,17),(0x30efabc9fd239be5d3b70,17,32),(0x2fbfd771fc9f8a8357b6c8,18,25),(0x60eda0dc1bd84e5aea5f34,18,30),(0x38303b2a87f72aa4de6d60,18,35),(0x1d784668dcf979430a3ad8,18,43),(0x135adb35cc4e674ae22fcdc,18,49),(0x1b3055a81672bd7f800a0c,19,19),(0xeebe11c78be677f593971e,20,50),(0x574eac356a3a187131c350,21,27),(0x75bcfe2ba1c72ea40d884,21,29),(0x2fbfd771fc9f8a8357b6c8,22,25),(0xecaa363c5ad85c649e8592,22,44),(0x5ce348aad795dc60abd816,22,49),(0x83d6d1a769b8ffaf467f76,23,54),(0x8f423bef080d36741018fc,24,35),(0x6621709b2fdb887a134f10,25,25),(0x7d6e5364615f4e38fbe830,25,29),(0x10c4f1164de4b3e2b2e95fe,25,45),(0x24e8c69a53389ef560703c,25,46),(0x2878299c24b539f716b4fa,26,44),(0xfd0115c4d7c12b91c5b7ee,26,50),(0x1ba9a431e5c676df2e3158,27,27),(0xc3b04f97321e485d0de6ec,27,29),(0x814d654067b167f449a8,27,38),(0x24e541d4c4ab7d2c119fe48,27,52),(0x4a8fb547726dabee1aab84,29,29),(0xcc07ae95bee1f7e1fcd270,29,30),(0x18229a1478441ec1b0f36,29,41),(0x25d7a77bc2ab33e2d555ea,29,43),(0x6e7b9bd8380176a6decf4c,31,31),(0x13bf5e7296ba6701e320d6,31,40),(0x77ebbad09210ffbfab242,33,44),(0xe1e9c90fc6a76625deead8,33,50),(0x3ae93d6135504868556bf,38,47),(0x479285fd5979b9f40ffb2a,38,50),(0x1a611552ef2752219b7d01,38,54),(0x2ffae4d32c2d8e794fef,40,43),(0x46336fe102b7a3a0dad13,40,47),(0x887c511b80e0eac846b69,40,54),(0x2dff74cc6eb8c58f4b5196,41,47),(0x247d7c1f107e3b6089fc17,41,50),(0x2d232c330af14fff7d58fc,41,54),(0x7a191d639a83b64f36ebf,42,46),(0x1881274ca79d3d3424a950,42,47),(0x12c6af6cf0111b4784bc83,42,53),(0x453b9d8fa04b6759a831d5,42,54),(0x1cca2036a67070eae77246,43,44),(0x3d505a65282789e597f417,43,45),(0x4302860b88a1de71780c4d,43,47),(0xb05605f82e644208dbed9,43,50),(0xfa49ea54b2fbec97affee,43,52),(0x35dd15872aae63b4cab6b0,43,54)]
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
theorem conclusion : AffineWireTree.Solves t1076 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1076

namespace W113Vega13.C08.N1079
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1079
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1079.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x82ab6f44895d07e07fca,0x1201001010011,[.raw 2 0x1f7ddf5 8 0x13802012f020704]⟩,⟨2,0x511ebbea35d9429ead10,0x2101001010011,[.raw 2 0x377ddf5 12 0x13802012f012d012c020708]⟩,⟨2,0x80f32819d5313ce159f8,0x1101001010021,[.raw 2 0x177ddfd 6 0x13802012702]⟩,⟨2,0x8af7349cd64d76d6c0c,0x1201011010011,[.raw 2 0x1f75df5 6 0x13102012f02]⟩,⟨2,0xd84d2f37120f750d6f6,0x1001011210011,[.raw 2 0x1f75df5 23 0x1290521051e0a1a2019051705150511050d6913012f02]⟩,⟨2,0x1bc68e14c06edf68d9f2,0x1001011210001,[.raw 2 0x1f75dfd 12 0x12e0207040138012f012706]⟩,⟨2,0x105be8f60185ecc84847c,0x1001010111200,[.raw 2 0x1f7757f 6 0x13302013602]⟩,⟨2,0xa6ea6d68f9496876616,0x1101011210001,[.raw 2 0x1775dfd 17 0x19351931012b012832233206320d013202]⟩,⟨2,0x5962020646fe9b95fab6,0x1001000211001,[.raw 2 0x1f7fd7d 17 0x137020535052c0220041e021d02190a0d]⟩,⟨2,0x300217842a1c3468c502,0x1101001210001,[.raw 2 0x177ddfd 8 0x12e020b04012702]⟩,⟨2,0x2ae8661e8d899c61d578,0x210100101100,[.raw 2 0x3ddf75f 6 0x12f02013102]⟩,⟨2,0x12b8d83ea017eab185f8,0x110111000112,[.raw 2 0x35d5fd7 25 0x19361931192c022b012a012632240a1f141e141b7d15013702]⟩,⟨2,0x6b4c3ea643bf3275ea28,0x110111200110,[.raw 2 0x35d5fd7 17 0x535052c0220041e021d02190a0d013702]⟩,⟨2,0x43ef89720b3eb6478c52,0x2001101110000,[.raw 2 0x3f5d5ff 10 0x13402012c020b020306]⟩,⟨2,0x38773b147f1b6dce9134,0x2010010000111,[.raw 2 0x3df7fd5 8 0x12c02012d020b04]⟩,⟨2,0xe7e0d4738c392d9ea12,0x2110010000111,[.raw 2 0x35f7fd5 8 0x12c020b04012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1079.length) := [(0x34a72ff7c3b3f7ddd610,3,33),(0x55bc4400f051b286006,3,38),(0x1e51b7cf4d2835ecf076,3,41),(0x132f236288bbb16d8cc,3,43),(0x7c91f315f61695dc8ced8,9,25),(0x300d9907577561fdec4,13,13),(0x8149593126130079a944,13,14),(0x7ebaa7203cd769beabb2,13,51),(0x1a1cc119367adf3a4c62c,13,55),(0x54a1f194b4abb7a25a,13,56),(0x4d7b6b101769f2bcc5c,14,16),(0x542c76032dd76c2120f8,14,29),(0x3fe023f52dc06bf453c,14,43),(0x3ceae45bca16220aef5a,14,44),(0x1c0d0d90fb57eb9d71fe,14,50),(0xb8646fdf7298225c9e5c,15,47),(0x16395f3056009b9fa0ae4,15,56),(0xc582ff11676669d06e1c,16,44),(0x16c866d3d38ac2a7dab6a,16,47),(0xae0ca747bec272bc65fe,16,55),(0xe25a161bfc8945a488e8,16,56),(0x46e93b9104a27b0a73ea,17,56),(0xfe7bdb23ee95b54614e2,18,52),(0x53e42b91a8adc4a2e530,20,20),(0x4a20eab6638b58a6540c,20,24),(0x2e6398ada313c7aae45d8,20,44),(0x2e2417c3a37a8ab78736,20,47),(0xd2a0b33aec656fcaff8,20,50),(0xa08e0c710acf72483fb6,20,55),(0x2d25a2df2955b2981aa6,23,52),(0xd132426af73238d3848,24,38),(0x1267bf05da306c64adfb0,24,44),(0xdbf232ad4d7278ee1d3a,24,47),(0x12d2021c3739b9fdf58d6,24,52),(0x3881b92e4e3bfa86a6ffc,24,55),(0x833840a12778a8d9d24,25,27),(0x1be7635c82000656f1b2,25,53),(0x100f7b7b5f0b4de39324a,25,55),(0x9a9b027edb444e090a04,26,56),(0x6863cdecf38d2b961a26,27,50),(0x635db7bae74921863c4e,27,52),(0x2d79fe8dee7dfafa7cca,29,38),(0xce5cc9b3683c3999e4,29,40),(0xc582ff11676669d06e1c,29,44),(0x57874f77563460413314,29,45),(0x1164b9c26bdd50e332c20,29,46),(0x12ce596e8eb8172576c60,29,52),(0x638aeb416cade25267ec,30,30),(0xd65a883435a7dbd3399c,30,47),(0x7afe12d4cde6f04f3c,31,32),(0xe7d27a709ce0594d9d98,31,36),(0x8a12dd4cb301cc5329e,31,40),(0x12fa1db560e0612eabc6,31,43),(0x542e9f6847d21e289552,32,47),(0x3437f8d4f49958c2baee,33,47),(0x4f89ccf9c4acbda225c8,33,55),(0x143db2668ad68777e4442,33,56),(0x22dca82a42f32cdf5889,38,39),(0x259bc51d25dcbdc0fc8,38,43),(0x565584dbb7b2dbce70cd,38,51),(0xc2ed4aa6d4a644216d6,39,40),(0x1d53fef956790d9e812,40,43),(0x114d5ee110310e286813,40,44),(0xa0c58c5564fc282634b,40,50),(0x12e636faa6ca95a8a67,41,55),(0x9bc8f9202fe4def7bc2,42,53),(0x42123a120af2e46158f5,43,44),(0x9453f30aec071df75cf,43,45),(0x3d85df07a64587e01e4d,43,47),(0x14ba94d81e03ae3a07f8,43,53),(0x6823cd8a52a92ef2bdd2,43,55),(0x2b7467227498710b642a,43,56),(0x8bbe417db2c6c6affbbf,44,53),(0x83215163ef219f6ecc65,45,45),(0x13b06f1aac0d4d78aa83a,48,55),(0xf7abaacb6cfdfa056aca,51,51)]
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
theorem conclusion : AffineWireTree.Solves t1079 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1079

namespace W113Vega13.C08.N1081
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1081
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1081.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x99f01b1,0x1101021010011,[.raw 2 0x177ddf5 6 0x13102013802]⟩,⟨2,0x265a8a,0x1101001210001,[.raw 2 0x177ddfd 8 0x12e020b04012702]⟩,⟨2,0xfadf069,0x10110201100,[.raw 2 0x3dd7f5f 12 0x1380201320131012e020b08]⟩,⟨2,0xc7de37f,0x1001010111200,[.raw 2 0x1f7757f 6 0x13302013602]⟩,⟨2,0x6eb95,0x110110201100,[.raw 2 0x35d7f5f 12 0x138020b0401320131012e06]⟩,⟨2,0xd7241,0x1101001210011,[.raw 2 0x177ddf5 12 0x1320131012e020b08013802]⟩,⟨2,0x2980d8c,0x110110201110,[.raw 2 0x35d7f57 8 0x127020b04012e02]⟩,⟨2,0x6d63223,0x1001010111002,[.raw 2 0x1f7757f 10 0x1380137013106013602]⟩,⟨2,0x4184bf,0x110111200110,[.raw 2 0x35d5fd7 17 0x535052c0220041e021d02190a0d013702]⟩,⟨2,0x63d0cae,0x2001101110000,[.raw 2 0x3f5d5ff 10 0x13402012c020b020306]⟩,⟨2,0x2154f99,0x2001101111000,[.raw 2 0x3f5d57f 8 0x12d02012c020b04]⟩,⟨2,0x3931b51,0x110111020011,[.raw 2 0x35d5ff5 27 0x64386431062b012901fa240a1f3c1e321d0a183c0d029315013902]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1081.length) := [(0x3204a,0,0),(0x63c96,0,1),(0x6409b,0,2),(0x63e2d,0,3),(0x6406f,0,4),(0x63a39,0,5),(0x640e7,0,6),(0x639b1,0,7),(0x63ee5,0,8),(0x63edb,0,9),(0x63e99,0,10),(0x63d4d,0,11),(0x63f05,0,12),(0x32090,1,1),(0x641bd,1,2),(0x63eab,1,3),(0x63d8b,1,4),(0x641fb,1,5),(0x63cf9,1,6),(0x63deb,1,7),(0x64065,1,8),(0x63a97,1,9),(0x63a0b,1,10),(0x6425b,1,11),(0x63fe5,1,12),(0x269d44ed,1,49),(0x372d312f,1,55),(0x321c2,2,2),(0x63de8,2,3),(0x63c1b,2,4),(0x63eab,2,5),(0x63c28,2,6),(0x63e28,2,7),(0x6400b,2,8),(0x6395e,2,9),(0x63a69,2,10),(0x640b3,2,11),(0x64118,2,12),(0x17b8f25f,3,3),(0x63e79,3,4),(0x63ec0,3,5),(0x63e30,3,6),(0x63f28,3,7),(0x63e58,3,8),(0x63f01,3,9),(0x63f30,3,10),(0x63e4e,3,11),(0x63e64,3,12),(0x1bc8d5a0,3,13),(0x55b5ffd1,3,15),(0x4d34e4e,3,32),(0x138c90b49,3,35),(0xa2de6c7f,3,39),(0x32b1485,3,43),(0x1da23016,3,50),(0x35bcbb01,3,55),(0x2c405f93,3,56),(0x31f6f,4,4),(0x63d48,4,5),(0x63de2,4,6),(0x63f28,4,7),(0x63e75,4,8),(0x63e43,4,9),(0x63f90,4,10),(0x63f6e,4,11),(0x64060,4,12),(0x32258,5,5),(0x6411c,5,6),(0x63fb5,5,7),(0x6409e,5,8),(0x63da9,5,9),(0x63a27,5,10),(0x63e6d,5,11),(0x63cd3,5,12),(0x322b7,6,6),(0x63ca4,6,7),(0x6433c,6,8),(0x63e74,6,9),(0x637ce,6,10),(0x63ab0,6,11),(0x63f26,6,12),(0x12f6b65f,6,29),(0x32196,7,7),(0x638cc,7,8),(0x64587,7,9),(0x64507,7,10),(0x63e11,7,11),(0x637bc,7,12),(0x32292,8,8),(0x6389c,8,9),(0x63692,8,10),(0x63f0e,8,11),(0x642b6,8,12),(0x323f6,9,9),(0x64684,9,10),(0x6397e,9,11),(0x6385f,9,12),(0x174b1659,9,44),(0x3261c,10,10),(0x63cbc,10,11),(0x63aab,10,12),(0x321cf,11,11),(0x64289,11,12),(0x321e6,12,12),(0x9d29dab,13,24),(0x71ef8c0,13,44),(0xdfde72c,13,55),(0xe9c190d,14,24),(0xf08ca6,14,43),(0x368c43e,14,44),(0x6fceeee,14,49),(0xe69a79c,20,44),(0x4381bdec,24,47),(0x412016c9,24,52),(0x22739fd2,24,55),(0x106a1325,24,57),(0xe7cf356,25,49),(0xe63c699,25,53),(0x5e1ad39,25,55),(0xf37155c,25,57),(0x957870,27,44),(0x996357f,27,49),(0x1d45ee7,29,32),(0x1b704de2,29,35),(0x1aed575f,29,36),(0xaf1c66,29,38),(0xb28bba2,29,44),(0x177867be,29,47),(0x5e7faf7,29,48),(0xdce89c6,29,49),(0x2a9e261f,29,52),(0xf3fb248,30,55),(0xf185d06,30,57),(0x89a8f71,31,49),(0x1b89be93,31,52),(0x2c4a43f0,35,49),(0x82a68473,35,53),(0xea52f54,36,53),(0x161fa55c,39,44),(0xa3d9fe,39,55),(0xe0b771,43,45),(0x365499e,43,55),(0x1fd2e02,43,57),(0xde87a1,44,44),(0x26186217,44,47),(0x7aaae97,44,53),(0x4d4d5468,44,56),(0x78e3bab,45,50),(0x178b882c,45,57),(0x24f46578,48,55),(0x16d5834a,49,49),(0x110afe08,49,55),(0x6aa9baeb,49,57),(0x2423a491,50,53),(0x1b9667cd,51,55),(0x3ac7ff44,52,57),(0x369f27f2,56,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x21f04,![21,6,30,-5,-2,-9,19,-34,17,-26,-40,7,8]),(0x65f5c,![7,3,5,0,15,-16,-5,-38,21,-39,-14,33,40]),(0x515c6,![13,-15,4,0,-10,-13,-36,-7,1,-10,40,-10,-3]),(83725,![26,11,-16,0,-34,17,-12,40,7,-23,-14,-4,25]),(0xbef05,![18,18,7,0,8,11,-22,-27,-2,-30,-27,40,2]),(0xf9a87,![4,10,38,0,-10,-35,-40,19,-33,1,37,13,7]),(0x16fd4c,![9,-5,18,0,10,-15,15,-40,3,-18,-12,30,5]),(73297,![3,-13,-7,0,0,17,-40,7,-3,-4,2,40,-8]),(0x178c22d,![0,1,-1,0,-2,3,1,4,-3,3,-1,-2,-3]),(0x9318a,![5,2,2,0,-9,-2,40,-12,22,-4,-18,-38,14]),(0x1dc51,![22,-32,-19,0,20,-40,13,-11,-19,34,34,-21,-10]),(0xa3d87,![11,29,3,0,29,-23,32,5,-26,22,-40,38,18])]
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
theorem conclusion : AffineWireTree.Solves t1081 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1081

namespace W113Vega13.C08.N1082
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1082
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1082.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0xb4df7fc,0x1000200111100,[.raw 2 0x1fff55f 8 0x130020139020904]⟩,⟨2,0x8200dc2,0x1001010111200,[.raw 2 0x1f7757f 6 0x13302013602]⟩,⟨2,0x4bed1f2,0x1101021010011,[.raw 2 0x177ddf5 6 0x13102013802]⟩,⟨2,0x3709f3e,0x1201011010011,[.raw 2 0x1f75df5 6 0x13102012f02]⟩,⟨2,0xc12dd76,0x10110201100,[.raw 2 0x3dd7f5f 12 0x1380201320131012e020b08]⟩,⟨2,0x7f42b,0x110110201110,[.raw 2 0x35d7f57 8 0x127020b04012e02]⟩,⟨2,0x2748330,0x1001010111002,[.raw 2 0x1f7757f 10 0x1380137013106013602]⟩,⟨2,0x2a77db7,0x110110201100,[.raw 2 0x35d7f5f 12 0x138020b0401320131012e06]⟩,⟨2,0x2575dc1,0x110211000011,[.raw 2 0x35f5ff5 17 0x1390205370532052c021d041804110f0d]⟩,⟨2,0x57b07d0,0x2001101111000,[.raw 2 0x3f5d57f 8 0x12d02012c020b04]⟩,⟨2,0x6f41afb,0x2001101110000,[.raw 2 0x3f5d5ff 10 0x13402012c020b020306]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1082.length) := [(0xd9707,0,0),(0x1b292c,0,1),(0x1b2d9a,0,2),(0x1b2ec7,0,3),(0x1b3214,0,4),(0x1b2d26,0,5),(0x1b35d0,0,6),(0x1b2829,0,7),(0x1b354f,0,8),(0x1b2b7f,0,9),(0x1b3056,0,10),(0x1b2f68,0,11),(0x1b2ebf,0,12),(0xd96fb,1,1),(0x1b2eaf,1,2),(0x1b310c,1,3),(0x1b352a,1,4),(0x1b3317,1,5),(0x1b3456,1,6),(0x1b2974,1,7),(0x1b32a3,1,8),(0x1b2e09,1,9),(0x1b2a2a,1,10),(0x1b2efc,1,11),(0x1b33b4,1,12),(0xcf209abc,1,55),(0xd9793,2,2),(0x1b2fdf,2,3),(0x1b3038,2,4),(0x1b2fa5,2,5),(0x1b315b,2,6),(0x1b3001,2,7),(0x1b2fc3,2,8),(0x1b302a,2,9),(0x1b2fc1,2,10),(0x1b2c23,2,11),(0x1b30c6,2,12),(0xd97fc,3,3),(0x1b2f96,3,4),(0x1b308e,3,5),(0x1b2efa,3,6),(0x1b30b5,3,7),(0x1b2ea5,3,8),(0x1b3089,3,9),(0x1b2ec6,3,10),(0x1b2f1f,3,11),(0x1b304c,3,12),(0x508b2a53,3,15),(0x83ddf7b,3,22),(0x128ea740,3,25),(0x119d5835,3,32),(0x12c8b7618,3,35),(0xc221857,3,39),(0xf52704,3,43),(0x55e298a5,3,50),(0x179e856,3,55),(0x25ad6f5a,3,56),(0xd95b3,4,4),(0x1b32b9,4,5),(0x1b2d72,4,6),(0x1b3721,4,7),(0x1b2b90,4,8),(0x1b3615,4,9),(0x1b2d6a,4,10),(0x1b2d8a,4,11),(0x1b2ce3,4,12),(0xd98d7,5,5),(0x1b2efd,5,6),(0x1b2d5e,5,7),(0x1b3092,5,8),(0x1b2ea8,5,9),(0x1b2b29,5,10),(0x1b3247,5,11),(0x1b32dd,5,12),(0xd933a,6,6),(0x1b2ec6,6,7),(0x1b2fdd,6,8),(0x1b2a0d,6,9),(0x1b2cd6,6,10),(0x1b3b66,6,11),(0x1b313c,6,12),(0x39cab0be,6,29),(0xd95b4,7,7),(0x1b2c96,7,8),(0x1b2d98,7,9),(0x1b35da,7,10),(0x1b2c58,7,11),(0x1b3335,7,12),(0xd9a02,8,8),(0x1b2c20,8,9),(0x1b296f,8,10),(0x1b379f,8,11),(0x1b2eb2,8,12),(0xd96a8,9,9),(0x1b332c,9,10),(0x1b30d2,9,11),(0x1b32ea,9,12),(0x6b47bdf,9,25),(0x74b1dee,9,49),(0xd9dbe,10,10),(0x1b2892,10,11),(0x1b2a80,10,12),(0xd9639,11,11),(0x1b2ca2,11,12),(0xd9908,12,12),(0xb19eabe,13,24),(0x168b11da,13,55),(0xdd179e8,14,24),(0x81538e,14,43),(0x3c2868e,14,44),(0x1481e8f,14,49),(0x665aa56,14,51),(0x3d199c,16,43),(0x2fa279f,16,51),(0x233cca6,16,55),(0x5ddeae,17,29),(0x56392ce,20,51),(0x4a2f1d,24,35),(0x8cca2de,24,45),(0x2395db23,24,47),(0x3326cdcd,24,52),(0x10f23629,24,55),(0x51eb3f,29,29),(0x7cb0d15,29,30),(0x1bfb33f2,29,35),(0x18965,29,43),(0x8fad609,29,47),(0x61cecfa,29,49),(0xaeb2891,29,52),(0xc867357,29,57),(0xa976852,30,55),(0x20e075,31,50),(0x830bf78,32,55),(0x579e1d0,33,55),(0x1603c606,35,44),(0xa8a23259,35,53),(0x2659efdb,36,47),(0x519f0cd9,36,50),(0xf652c7,40,50),(0x2f02e21,43,45),(0x1fe54b,43,47),(0x1dfe0c5,43,53),(0x4aea51c,43,55),(0x2a47eda,43,57),(0x725f754,44,44),(0x2656af9c,44,47),(0x363be58d,44,50),(0x72736ab,44,51),(0x1be39a8c,45,48),(0x75666e1,45,50),(0x72ec451,47,50),(0x376a355,47,57),(0x21908834,48,55),(0x559f438,49,55),(0x2cda455d,50,53),(0x2049eafe,50,56),(0xe119327,50,57),(0x3e7bd489,51,55),(0x3188d9df,51,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x5d197,![14,-12,-9,-4,-35,22,27,26,2,32,-8,-29,-40]),(0xbe982,![5,4,6,0,-4,3,23,-34,29,-27,-40,19,30]),(0xdf443,![4,-5,18,0,4,-4,-37,-9,-21,-16,10,40,9]),(0xbf9bd6c,![1,2,1,0,-1,0,0,4,-3,0,-2,0,3]),(0x6f932,![6,-12,11,-3,-21,-14,16,15,-19,18,25,-40,-6]),(0x98400,![35,23,10,-3,-27,-3,-40,25,-19,-1,4,22,-2]),(0x5f017,![35,-40,-11,-13,-21,-26,9,-24,29,-31,25,23,-31]),(0xac0ee,![4,21,-14,0,-7,24,31,-9,29,12,-40,10,-22]),(0x36808,![9,29,-4,0,-8,7,-28,40,-12,20,1,4,-17]),(0x144b09,![10,-9,-2,0,-6,-9,-40,39,-22,-6,28,-14,1]),(0x9aabc9,![0,3,1,0,-3,1,3,3,-2,4,-1,-3,-1]),(0x1aae8,![3,26,10,0,-27,7,28,26,-15,40,-10,-28,-10])]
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
theorem conclusion : AffineWireTree.Solves t1082 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1082

namespace W113Vega13.C08.N1084
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1084
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1084.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x15d2bfe6,0x1000100111200,[.raw 2 0x1fdf57f 10 0x1300201380137012e06]⟩,⟨2,0x6f25d7d,0x110110200110,[.raw 2 0x35d7fd7 10 0x137022204012e020304]⟩,⟨2,0x595db35,0x110110201110,[.raw 2 0x35d7f57 8 0x127020b04012e02]⟩,⟨2,0x1fcf6be,0x110110201100,[.raw 2 0x35d7f5f 10 0x12f020704012e020104]⟩,⟨2,0x939ec15,0x1201011010011,[.raw 2 0x1f75df5 6 0x13102012f02]⟩,⟨2,0xf92c71,0x2001101111000,[.raw 2 0x3f5d57f 8 0x12d02012c020b04]⟩,⟨2,0x30c84ce,0x210100101100,[.raw 2 0x3ddf75f 6 0x12f02013102]⟩,⟨2,0x1ee3fe4,0x2010010001111,[.raw 2 0x3df7f55 10 0x12c0203040134020b04]⟩,⟨2,0x7756188,0x2110010000111,[.raw 2 0x35f7fd5 8 0x12c020b04012d02]⟩,⟨2,0x9f9bea,0x2110010001111,[.raw 2 0x35f7f55 10 0x12c020b020306013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1084.length) := [(89175,0,0),(0x2ba8c,0,1),(0x2ba17,0,2),(0x2ba08,0,3),(0x2b84b,0,4),(0x2b9d6,0,5),(0x2bbdf,0,6),(0x2bacd,0,7),(0x2bab8,0,8),(0x2bb5b,0,9),(0x2b9c3,0,10),(0x2bbb5,0,11),(0x2ba4d,0,12),(89280,1,1),(0x2ba0b,1,2),(0x2b9ed,1,3),(0x2ba8d,1,4),(0x2ba0e,1,5),(0x2b96f,1,6),(0x2b929,1,7),(0x2b994,1,8),(0x2b6ad,1,9),(0x2ba3d,1,10),(0x2b9dd,1,11),(0x2b969,1,12),(0x5a21784,1,29),(0x6161dc85,1,47),(89315,2,2),(0x2b9f8,2,3),(0x2b99b,2,4),(0x2b9dd,2,5),(0x2b99d,2,6),(0x2ba4d,2,7),(0x2b9c4,2,8),(0x2b919,2,9),(0x2baf3,2,10),(0x2ba7b,2,11),(0x2b967,2,12),(89338,3,3),(0x2ba18,3,4),(0x2b9ff,3,5),(0x2b9e1,3,6),(0x2b9f9,3,7),(0x2b9f6,3,8),(0x2ba20,3,9),(0x2b9ac,3,10),(0x2b9b1,3,11),(0x2ba05,3,12),(0x216f1a25,3,21),(0x4247fe6f,3,25),(0x2e0bdcf5,3,28),(0x3cad482b,3,32),(0x20216bea,3,39),(0x12ba6184d,3,51),(0x572f1309,3,53),(89631,4,4),(0x2b9ba,4,5),(0x2b91e,4,6),(0x2b931,4,7),(0x2b9f5,4,8),(0x2bab0,4,9),(0x2b958,4,10),(0x2b9b2,4,11),(0x2bd27,4,12),(89397,5,5),(0x2ba74,5,6),(0x2ba38,5,7),(0x2ba2b,5,8),(0x2bbe8,5,9),(0x2b8f8,5,10),(0x2b81c,5,11),(0x2ba1e,5,12),(89318,6,6),(0x2bb05,6,7),(0x2b98d,6,8),(0x2bab8,6,9),(0x2b9d6,6,10),(0x2b736,6,11),(0x2b801,6,12),(0x1ef8bb43,6,50),(89280,7,7),(0x2b9f8,7,8),(0x2b8fd,7,9),(0x2b98d,7,10),(0x2b9db,7,11),(0x2b920,7,12),(0xb6144036,7,44),(0x1226e90f,7,45),(89308,8,8),(0x2baa3,8,9),(0x2b9f5,8,10),(0x2b8bb,8,11),(0x2b99e,8,12),(89100,9,9),(0x2b836,9,10),(0x2b7ea,9,11),(0x2b881,9,12),(89452,10,10),(0x2bd4e,10,11),(0x2b935,10,12),(89947,11,11),(0x2b703,11,12),(0x1b5178c4,11,29),(0x5c777fa4,11,50),(89506,12,12),(0xfb82334,13,50),(0xb5ab646,14,53),(0x1a21357,16,29),(0x1142737,16,43),(0x240a5c0,16,51),(0x10da4966,16,56),(0x2c20e0,19,29),(0x2fa186,24,40),(0x40f3f0,24,43),(0x89701,24,45),(0x18aa7c8,24,46),(0x41ee08e,24,47),(0x125d3443,24,52),(0x39850c7,25,29),(0xe67d116,25,44),(0x34b831c,25,45),(0xdcdaa0,26,29),(0x1ec3dbb,29,30),(0xc191c33,29,31),(0xc137e2,29,43),(0xed02b10,29,44),(0x1d839fd7,29,47),(0x16ea9bad,29,53),(0x112500b6,29,56),(0x1708e01,31,50),(0x1ed4cd6,32,53),(0x4774a7d9,34,55),(0x423709e6,35,44),(0x687333c7,35,50),(0xc4f6532c,35,53),(0x19f331cb,36,46),(0x25eda5af,36,47),(0x56b0018f,36,50),(0x5cf2a4f1,36,51),(0x4babdcb5,36,56),(0x1a4046,40,43),(0x1557d4c,40,50),(0x3c5817a,43,45),(0x129e49b,43,47),(0x1bb8021,43,50),(0x324b342,43,52),(0x10b400a9,44,49),(0x39a65a60,44,51),(0x17c56446,44,55),(0x2d7ba23d,44,56),(0x33ef53f8,45,55),(0x272a03a3,45,56),(0x31ac667,46,55),(0x4c757246,47,48),(0x4270b459,47,50),(0x42e0324b,47,55),(0x2268ce20,47,56),(0x4d113412,50,55),(0x110ea80d,51,53),(0x4a4c7bc6,52,55),(0xec0d308,53,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x647f5f,![2,-4,-2,0,-3,1,2,4,2,1,2,-4,-3]),(0x4e4fcc,![3,1,1,0,-4,2,3,-2,0,1,-4,1,-1]),(0x1d09b3,![13,-32,-7,0,18,13,1,-20,3,-40,-11,4,-9]),(0x3d6068,![14,0,10,0,-19,-26,0,8,-4,-18,26,40,-18]),(0x1bf92b,![16,-6,-1,0,-40,14,32,12,4,23,-9,-15,-26]),(0xf33c4,![40,-6,-7,0,9,-1,-30,2,-22,-8,13,-38,-16]),(0x2dc0eb,![6,37,19,0,-40,-27,-6,25,-17,-23,40,26,-6]),(0x2cc3c,![0,17,32,0,-34,-3,37,-40,-7,15,-24,14,24]),(0xdb11ba,![1,0,0,0,3,1,-2,-4,-1,-3,-1,1,1]),(0x799c5,![6,-3,-2,0,35,7,-18,-40,-14,-32,-9,13,15]),(0xa38b6,![1,-6,2,0,-10,-5,-1,-1,1,-6,14,40,-17])]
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
theorem conclusion : AffineWireTree.Solves t1084 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1084

namespace W113Vega13.C08.N1089
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1089
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1089.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 26 → CachedRows.Data := ![⟨2,0x304a826311df043041e8a,0x2000100111000,[.raw 2 0x3fdf57f 24 0x13c02022a01260a210a1f0a1a0a160a112e0e140d01a513]⟩,⟨2,0x13e622be62f274400d66c,0x1000100211000,[.raw 2 0x1fdfd7f 25 0x13c02032a02fc231420141e141c561b281a0a0e140d028913]⟩,⟨2,0x19ee23020d558079fde92,0x1001010121110,[.raw 2 0x1f77757 30 0x1330201044b3c643932387d2f062b01280a1f321d1e19280e0a0d01af17]⟩,⟨2,0x8d3c3ff25f69df1f81ba,0x1001010111200,[.raw 2 0x1f7757f 6 0x13302013602]⟩,⟨2,0xf0da64e9385d0b29224,0x110112001100,[.raw 2 0x35d7f5f 8 0x13902012e020104]⟩,⟨2,0x113e9a7df7b90aa32f55a,0x120111001100,[.raw 2 0x37d5f5f 29 0x13902323c19335032372e052c012b6e22161d0c160211120e220d6e19]⟩,⟨2,0x1f581cd688a64d936bc4,0x10110201110,[.raw 2 0x3dd7f57 10 0x127020131012f012e06]⟩,⟨2,0x473d9ce6ffcc7032fb64,0x110110200110,[.raw 2 0x35d7fd7 10 0x137022204012e020304]⟩,⟨2,0x3875bd8cdc16a009ef4e,0x110110201100,[.raw 2 0x35d7f5f 10 0x12f020704012e020104]⟩,⟨2,0x26bb404344a6680466474,0x1001002110001,[.raw 2 0x1f7f5fd 8 0x12e020139020104]⟩,⟨2,0x349210f40116a2935334,0x120101010001,[.raw 2 0x37dddfd 38 0x4b3c643932387d2f062b01280a1f321d1e19280e0a0d01af17013c0139012c0223040902010c]⟩,⟨2,0x1dc56d39cb94572925d4,0x110101020001,[.raw 2 0x35ddffd 30 0x4b3c643932387d2f062b01280a1f321d1e19280e0a0d01af170133020104]⟩,⟨2,0xcd1375c6f0269ebebc20,0x2000100111010,[.raw 2 0x3fdf577 23 0x13c020104193a1939192f192e022b01280126320e6411]⟩,⟨2,0x1c8243f96a14abecbeaa8,0x2010010000111,[.raw 2 0x3df7fd5 10 0x12c020131012f012d06]⟩,⟨2,0x9cb295603fb78369d998,0x1020010000111,[.raw 2 0x1ff7fd5 23 0x12c02233c0a39022646230a1e181d0a1c460932035513]⟩,⟨2,0x6ab54e27936b72860978,0x120100101100,[.raw 2 0x37df75f 35 0x12f020187394133413201872d01822c032b0221341d36191a1602150414540d02931b]⟩,⟨2,0xc5b6f0184e8342041b24,0x10102101100,[.raw 2 0x3ddf75f 10 0x1390132012e06013102]⟩,⟨2,0x1a97de91d3ff3e484ffc,0x1100100121000,[.raw 2 0x17df77f 33 0x13c0131012f065f39053773335f32042b0221041f2c1d26190615240e020d6e19]⟩,⟨2,0x12128e970f6a308db2bc0,0x120101110000,[.raw 2 0x37dd5ff 33 0x4b3c193932386437322f032b01280226192501fa23321d01af17012c0209020306]⟩,⟨2,0x473d9ce6ffcc7032fb64,0x20101111000,[.raw 2 0x3fdd57f 44 0x3db3c05ee397d3303a93201fa2e192d062b012803f42301be1d641928163c0d048d1b0131012f012c020908]⟩,⟨2,0x57aa8085e10f1b9f119a,0x1021011010011,[.raw 2 0x1f75df5 35 0x187394133413201872d01822c032b0221341d36191a1602150414540d02931b012f02]⟩,⟨2,0x4c1d018a9fc0e1f9745a,0x1001211010011,[.raw 2 0x1f75df5 21 0x53b0531052d052c021f041d021902180a11012f02]⟩,⟨2,0x2cac2e84a32473794912,0x1001011210011,[.raw 2 0x1f75df5 26 0x12901260a210a1e141a40190a170a150a130a0d01d215012f02]⟩,⟨2,0x2d0e683327ee87665d40,0x1101011020011,[.raw 2 0x1775ff5 11 0x131021932012b01261907]⟩,⟨2,0xe93750b4cdd187ce098,0x1020010100110,[.raw 2 0x1ff77d7 41 0x13c0137012c022302090a0196397d2f7d2d0b2b05280126781d0a160a12320e01fa0904a60303a919]⟩,⟨2,0x18127f1969fb6501a92fc,0x2001010111100,[.raw 2 0x3f7755f 17 0x133020a3c052f021f021d0219040e050d]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1089.length) := [(0x472e369e5b44df164d64,3,38),(0xcbef7793e229aa93c31c,3,40),(0x10aae553f86e4f47d9908,9,40),(0x40482e50e9bf40e4fe5ee,9,41),(0x10a8ed5e77ae8c80038d0,9,42),(0x4da0518550e31c8236244,13,14),(0x4b0f5933986b67ec6614,13,18),(0x2dedd94590fab5897594,13,26),(0x22dd4171bff32026deb6,13,43),(0xef0f100d4168c30c269e,13,49),(0x2332bff428b7034296328,14,14),(0xa3c5868fabca7613cff2,14,43),(0x53608c83d16cfcc577f0,16,26),(0x148b172269237bcddd690,17,17),(0x144c4259f4926a000d7e4,17,49),(0x28a8fe7080d6bc0c237fc,17,60),(0x37cee28b310f5dc7551c,18,49),(0x10507026300f69865be0c,22,31),(0x4b707015b3b5298dc6960,22,44),(0x336816a9265f8ce370d4,23,29),(0x36a68053352eac6746dc,24,24),(0xd2ad197c5acd9bd3f6ec,24,25),(0x7f77303fd9cc733ca4e4,25,25),(0x1cb7bd6ea20da75e63bc2,25,46),(0x6fd0048c686d4b9eac2c,25,52),(0x38304e775d429e1b02a8,25,53),(0x1cebe8faecfe7f5f25740,26,26),(0x4a1bf370fc4234cb5c202,26,60),(0x2a89853425775cb2ccd08,27,27),(0x1a77fc17a09eaa0b0a178,27,50),(0x11ca8c2e4955228991c4,28,29),(0x1cbb52f7b5839dc241ca,28,43),(0x21d7f6f48a6710644132,28,60),(0x3c1f2925ac55d1bb7768,29,29),(0x1c52311ea1c2117cc1480,29,30),(0x43642a1cf1f87da26f6,29,42),(0x6aee2972d5a10666ad88,29,43),(0x3ee0eea697783c2b6b360,29,56),(0x2e8f70289b0a9cdef0d2,30,43),(0xae768122bafeaf394450,30,50),(0xbf98099fd4391423de9e,31,44),(0x37c9bb4afeacc933d390,31,50),(0x222ba69ec465e768bcf2,32,43),(0xedd95c774d994ac22dc,33,33),(0x1f6914a4dc490c9f7c534,33,47),(0x378a4d4146245c775943c,33,60),(0x204e1d06dc082761766de,35,38),(0x33d9ef0557d18743db4ca,35,42),(0x17f2733a597519e5f1ba0,35,43),(0x2cca368b1ef66ceecd90,38,47),(0xddcee83e680df24a321a,38,50),(0x1c24519714f74f69fca6,38,51),(0x25b0957b14db7b3b67ba,38,58),(0x4c819cdf4a49aebc0a54,38,60),(0xc99263ddc035780a2f5,40,43),(0x8d22d30e2a87e69b7a97,40,57),(0x6fae08538c21d8381acd,40,60),(0xbdb3829f886d8821a51f,41,60),(0x2eb47a17906a479b7c0e,42,57),(0x212c8755d220a9d494f0e,42,60),(0x74bc2e0c0976e47d49fa,43,45),(0x5b7159d60cf3801487c3,43,47),(0x1d18be3e224fbc9acb84,43,50),(0x209a90c4e8b3411518867,43,60),(0x463c6215349345a1c352,53,53)]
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
theorem conclusion : AffineWireTree.Solves t1089 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1089

namespace W113Vega13.C08.N1090
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1090
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1090.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x314f23e8cc1ad606370,0x1000100111200,[.raw 2 0x1fdf57f 6 0x13002013c02]⟩,⟨2,0x1d758936dcaa3622b2c,0x1000210101100,[.raw 2 0x1ff775f 26 0x13b02012901261421401d0a1c0a1b0a1a0a140a130a0d01d215]⟩,⟨2,0x1c7df3dd276c0fc5bc,0x110110201100,[.raw 2 0x35d7f5f 10 0x12f020704012e020104]⟩,⟨2,0x1043d7ba613790d2d8,0x10110201110,[.raw 2 0x3dd7f57 10 0x127020131012f012e06]⟩,⟨2,0x20406f38a40ffcc584,0x110110200110,[.raw 2 0x35d7fd7 10 0x137022204012e020304]⟩,⟨2,0x20206e4c49ee70b3982,0x1001010121100,[.raw 2 0x1f7775f 25 0x1330219380f2f012b0a2302210a1f0e1d0410080d1e013715]⟩,⟨2,0x10c2a84fe30c3858db0,0x110101020011,[.raw 2 0x35ddff5 25 0x19380f2f012b0a2302210a1f0e1d0410080d1e013715013302]⟩,⟨2,0x551c66b5769434ab60,0x110112000110,[.raw 2 0x35d7fd7 8 0x13702012e020304]⟩,⟨2,0x5fcd9a1deff95ec690,0x110112001110,[.raw 2 0x35d7f57 8 0x139020104012e02]⟩,⟨2,0xed4f22f80f8bd5d0,0x2001101110000,[.raw 2 0x3f5d5ff 12 0x134020131012f012c020308]⟩,⟨2,0x37432ffc9be344d544,0x2101101110000,[.raw 2 0x375d5ff 12 0x1340131012f06012c020304]⟩,⟨2,0x1a2415389137d6f0f8c,0x210100101100,[.raw 2 0x3ddf75f 6 0x12f02013102]⟩,⟨2,0x39c98ed4a9df67864c,0x1021011010011,[.raw 2 0x1f75df5 35 0x187394133413201872d01822c032b0221341d36191a1602150414540d02931b012f02]⟩,⟨2,0x70fd7cd9ee1f63219c,0x2010010000111,[.raw 2 0x3df7fd5 10 0x12c020131012f012d06]⟩,⟨2,0x11b4a532667aed1c734,0x2010010001111,[.raw 2 0x3df7f55 12 0x12c02030401340131012f06]⟩,⟨2,0x86cedbb97972ec846c,0x1001002110001,[.raw 2 0x1f7f5fd 8 0x12e020139020104]⟩,⟨2,0x165108b971cdf0ad2e,0x1001010111200,[.raw 2 0x1f7757f 6 0x13302013602]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1090.length) := [(0x4c0664da6b86a429bd0,3,13),(0xb3c26ff365dbb55e508,3,15),(0x6573a3c8d40d151d1f0,3,21),(0x53a154a0793bf33628,3,22),(0xc4af0fc2bdd99daaca0,3,33),(0xf29c699a242e7a8718,3,38),(0x47c974e1bb1e213790,3,40),(0x70e5d4c9402e731268,3,41),(0x114322b093da2a9e554,3,43),(0x12d8e47621d0b45f7e8,9,23),(0xe42b95bc3df1381830,13,14),(0x3698aad40a5d0c9ee4,13,43),(0x31fd757c61e3eeb9c6c,13,44),(0x572a2d5d517cf8e5740,14,35),(0x218ed1c075f53675d6c,14,44),(0x1d22922c31fd9297ef4,14,49),(0x117c5f2701cc1f31988,14,57),(0x1c649939f4011da69b2,15,51),(0x1ff92efc85b0d7e558,16,17),(0x75ec6f2e2b12547238,16,35),(0x164209bfaf4a7574eb0,16,48),(0xf29562bf1a65c3f9cc,16,50),(0xe74441071f618f49d2,16,51),(0x8e790e604fe4adbee8,17,35),(0x3010bee8e6916d98dc8,17,47),(0x7cdbb7b32b429920600,17,49),(0x3a64c931ee39052b7e8,17,56),(0x4799d80c9e1f80790a0,18,35),(0x39a08e2b1bf0b814b10,19,35),(0xa333190cd8fb783c110,20,35),(0x83a2ab3b8108a75b0c,20,57),(0x128622fb9b727d56184,22,57),(0x119b0958dcb96d2a00,23,35),(0x3684b226d1ceba64d90,24,35),(0x105fccadb744355ce20,24,47),(0x1f63aa96b02139ec44a,24,51),(0x1bcb3cef857a7ef200,25,25),(0x40a7e6e62438e4da6a0,25,58),(0x15da8bc8c6dc8f5bf00,26,56),(0x22fbeb70919c4ff8168,27,47),(0x25ceb7e9eef5887143c,27,57),(0x7b98f491cd9421a530c,27,58),(0x2b2d221293427b7e298,29,29),(0x104965355039ee1a808,29,46),(0x262c2524f7e9b351884,29,47),(0x3cce53c1cc6af719e20,29,52),(0x341e7548d8eaaa065d0,31,35),(0x16ade8e761c0dcc94f8,32,50),(0x1ba93c95b82fc8f47f8,32,56),(0x177ef04a3a3d7c025e8,33,35),(0x22fbbbec1ec33195aa4,33,47),(0x3add927bb285115a93c,33,50),(0x11b87c18e372a50b220,34,43),(0xc6247f0bace9ccbaa8,35,42),(0x1411d94581c62d2110,38,50),(0x9186dbb1406dcb31a,38,51),(0xa84025ea71da1d03b8,38,59),(0x3a5583a2cba90fea3,40,51),(0x35bbe3271080abf9a,40,57),(0x46866676f851c00c90,41,50),(0x297758847efc861ed4,42,47),(0x427ffa7b3e569b11a4,42,50),(0x485d4172a61aaa5978,43,45),(0x42296da4d3a6c79310,43,47),(0x98759d6d8ad06c089e,43,56),(0x18db0751224a8ab444,43,59),(0x35544d474c9f9170486,44,44),(0xf829e204fcacce3b52,44,51),(0x2552bf6ec8a135754c8,47,53),(0x767273bb62d94852ea3,48,51),(0xde95b5b026897c2ba0,50,56),(0xed57cfa47feab37e22,51,56),(0x96034152e494e6b364a,51,59),(0x627a988660c01f0924,57,57),(0xa96476cd4e996375ce,59,60)]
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
theorem conclusion : AffineWireTree.Solves t1090 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1090

namespace W113Vega13.C08.N1091
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1091
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1091.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x53b56,0x1000100121100,[.raw 2 0x1fdf75f 8 0x13002013b020704]⟩,⟨2,41514,0x110110200110,[.raw 2 0x35d7fd7 10 0x137022204012e020304]⟩,⟨2,94436,0x110110201100,[.raw 2 0x35d7f5f 10 0x12f020704012e020104]⟩,⟨2,0x19deb,0x110101020011,[.raw 2 0x35ddff5 24 0x1963b019638062b01290a213c1f3c1d3c1002c511013302]⟩,⟨2,21194,0x2101101110000,[.raw 2 0x375d5ff 10 0x134020b04012c020304]⟩,⟨2,71069,0x2101101111000,[.raw 2 0x375d57f 8 0x12d020b04012c02]⟩,⟨2,92573,0x110112000110,[.raw 2 0x35d7fd7 8 0x13702012e020304]⟩,⟨2,56441,0x110112001110,[.raw 2 0x35d7f57 8 0x137020304012e02]⟩,⟨2,34137,0x1001010121100,[.raw 2 0x1f7775f 24 0x1330201963b019638062b01290a213c1f3c1d3c1002c511]⟩,⟨2,4583,0x1101010210011,[.raw 2 0x1777df5 12 0x13102220401390132012e06]⟩,⟨2,99514,0x1001010111200,[.raw 2 0x1f7757f 6 0x13302013602]⟩,⟨2,35707,0x2010010000111,[.raw 2 0x3df7fd5 8 0x12c02012d020b04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1091.length) := [(36131,0,0),(71844,0,1),(71740,0,2),(71920,0,3),(71789,0,4),(72117,0,5),(72311,0,6),(71655,0,7),(72074,0,8),(71949,0,9),(71725,0,10),(71869,0,11),(71758,0,12),(35999,1,1),(71946,1,2),(71921,1,3),(71847,1,4),(71943,1,5),(71935,1,6),(71949,1,7),(71912,1,8),(71939,1,9),(71979,1,10),(71945,1,11),(71966,1,12),(0xa5b1d,1,47),(0x8ef5c,1,56),(36043,2,2),(71962,2,3),(72149,2,4),(71781,2,5),(71533,2,6),(72129,2,7),(71768,2,8),(71879,2,9),(72045,2,10),(71939,2,11),(72068,2,12),(35969,3,3),(71920,3,4),(71918,3,5),(71933,3,6),(71974,3,7),(71936,3,8),(71920,3,9),(71949,3,10),(71943,3,11),(71935,3,12),(0x28e56,3,13),(0x5adf4,3,14),(0x4325d,3,15),(0xeeaab,3,16),(0x1ada6,3,26),(0x11230d,3,33),(0x75ba26,3,35),(0x288ab,3,43),(0x1610b5,3,49),(0x41a6b7,3,59),(36335,4,4),(71530,4,5),(71084,4,6),(72228,4,7),(71547,4,8),(71782,4,9),(72132,4,10),(71988,4,11),(72027,4,12),(36089,5,5),(72469,5,6),(71682,5,7),(72172,5,8),(72015,5,9),(71762,5,10),(71885,5,11),(71813,5,12),(36540,6,6),(71430,6,7),(72456,6,8),(72106,6,9),(71590,6,10),(71852,6,11),(71705,6,12),(36111,7,7),(71715,7,8),(71870,7,9),(72122,7,10),(72002,7,11),(72077,7,12),(36090,8,8),(72006,8,9),(71783,8,10),(71884,8,11),(71816,8,12),(35985,9,9),(71876,9,10),(71920,9,11),(71913,9,12),(36049,10,10),(71994,10,11),(72045,10,12),(35971,11,11),(71975,11,12),(0x14bfa7,11,44),(0x27c168,11,47),(0xe00cc,11,59),(36003,12,12),(0x25812,14,44),(0x6a8d8,14,47),(23759,14,49),(0xa0e59,16,35),(0x6ba79,16,57),(0x31ec8,16,59),(0x34ccc,17,47),(0x88b04,17,56),(0xad764,17,58),(79073,20,35),(59505,21,50),(59888,23,50),(14974,24,35),(0x232e9,24,47),(0x1f190,24,50),(9289,25,57),(0x2af1e,25,59),(83435,26,47),(86062,26,56),(19783,27,56),(0xc1afe,29,35),(0x87817,29,47),(0x22ea8,29,57),(0x9099b,29,59),(98429,30,50),(91520,31,50),(0x364b6,31,56),(0x7e862,33,47),(0x264fb9,34,35),(22915,34,51),(0x19cc16,34,59),(0x1bf08a,35,44),(0x1642c5,35,56),(0x1efc71,35,58),(0xf9f31,36,59),(0x6a263,39,50),(16883,40,57),(307,43,43),(5043,43,44),(32338,43,47),(16070,43,50),(53809,43,56),(74120,43,58),(0x8a9de,44,44),(0x41350,44,48),(0xbf17f,44,50),(0x7ebd7,44,51),(0x57aa2,44,59),(0x10e576,47,48),(0x28d8e,47,53),(41157,48,48),(0xe5aca,49,51),(0x11abad,49,59),(0x95a2e,50,53),(0x31562,50,56),(0x82120,50,57),(0xbc50e,50,58),(0xbc0cf,51,58),(0x18543a,56,59),(0x5881d,57,57),(0xb62ad,57,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x2723b,![0,2,4,0,0,-1,1,-2,-1,-2,-3,2,2]),(499,![16,-1,-14,0,-28,19,40,-19,18,6,-14,-4,-9]),(4885,![2,1,-2,0,3,2,-1,-4,-2,-1,0,1,-1])]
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
theorem conclusion : AffineWireTree.Solves t1091 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1091

namespace W113Vega13.C08.N1092
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1092
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1092.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x1f783,0x110112000110,[.raw 2 0x35d7fd7 8 0x13702012e020304]⟩,⟨2,42013,0x110112001110,[.raw 2 0x35d7f57 8 0x139020104012e02]⟩,⟨2,0x48c75,0x1000100121100,[.raw 2 0x1fdf75f 10 0x13002013a0209020706]⟩,⟨2,64191,0x110110200110,[.raw 2 0x35d7fd7 12 0x13a0135012706012e020304]⟩,⟨2,94926,0x110110201100,[.raw 2 0x35d7f5f 10 0x12f020704012e020104]⟩,⟨2,46956,0x110101020001,[.raw 2 0x35ddffd 35 0x1963a01fa3901963832357d2f192e7d2c0b2b012a05286e1d1e1203f4190133020104]⟩,⟨2,0x218cd,0x110101020011,[.raw 2 0x35ddff5 21 0x193a1938012b01290a210a1f141d0a106411013302]⟩,⟨2,95004,0x2101101111000,[.raw 2 0x375d57f 8 0x12d020b04012c02]⟩,⟨2,21974,0x2110010000111,[.raw 2 0x35f7fd5 8 0x12c020b04012d02]⟩,⟨2,70515,0x1001010111200,[.raw 2 0x1f7757f 6 0x13302013602]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1092.length) := [(22389,0,0),(45418,0,1),(45276,0,2),(45397,0,3),(44585,0,4),(45414,0,5),(45494,0,6),(45288,0,7),(45421,0,8),(45415,0,9),(45418,0,10),(45456,0,11),(45417,0,12),(22643,1,1),(44634,1,2),(45194,1,3),(44825,1,4),(45421,1,5),(45692,1,6),(44948,1,7),(45474,1,8),(45383,1,9),(45382,1,10),(45302,1,11),(45373,1,12),(54664,1,14),(22650,2,2),(45232,2,3),(46171,2,4),(44983,2,5),(44160,2,6),(45998,2,7),(44746,2,8),(44976,2,9),(45646,2,10),(44650,2,11),(44769,2,12),(22589,3,3),(45405,3,4),(45166,3,5),(45178,3,6),(45208,3,7),(45178,3,8),(0x23fd71,3,9),(45166,3,10),(45182,3,11),(45179,3,12),(0x1b6850,3,14),(0x3c937,3,17),(0xa4605,3,19),(0x1a98a,3,27),(0x65457,3,28),(0xcde11,3,33),(0x757555,3,47),(0x85e93,3,49),(0x6628c9,3,51),(0x405e6a,3,58),(22996,4,4),(44923,4,5),(43973,4,6),(46311,4,7),(44678,4,8),(44998,4,9),(45487,4,10),(44863,4,11),(44844,4,12),(22669,5,5),(45724,5,6),(44831,5,7),(45427,5,8),(45336,5,9),(45079,5,10),(45431,5,11),(45406,5,12),(23256,6,6),(44360,6,7),(45863,6,8),(45661,6,9),(45356,6,10),(45632,6,11),(45741,6,12),(22813,7,7),(44770,7,8),(44840,7,9),(44912,7,10),(44946,7,11),(44847,7,12),(22763,8,8),(45423,8,9),(45200,8,10),(45418,8,11),(45479,8,12),(22664,9,9),(45055,9,10),(45411,9,11),(45393,9,12),(0x2b076,9,25),(0x24b5c3,9,29),(0x61c32,9,31),(0x4a270b,9,36),(88278,9,49),(0x256ed6,9,53),(0x1716ca,9,56),(22332,10,10),(45354,10,11),(45229,10,12),(22625,11,11),(45391,11,12),(0x337c1,11,47),(22707,12,12),(34684,14,14),(0x6b52c,14,44),(0x328ba,14,49),(0x981bb,14,53),(44875,16,35),(0x1d9a4,16,50),(0x34d74,16,57),(0xfcc89,16,58),(0x226ee,17,44),(4051,17,53),(0xae1d2,17,56),(29508,18,58),(55123,20,57),(0x19e4d,21,50),(0x21855,22,50),(0x5bea0,25,50),(0x2b606,25,58),(0x6ad33,27,56),(0xb7f12,29,35),(0xf738b,29,47),(0x8d704,29,57),(0xea50d,29,58),(0x1c59c,30,50),(0x356b2,31,47),(0x1f1c5,31,50),(0x2ce90,31,51),(0x189b6,31,58),(54793,35,40),(0xa4b43,35,44),(0x6465a,35,50),(45423,35,56),(0x95c1f,36,57),(0x88620,39,57),(131,40,43),(17971,40,57),(30,43,43),(38125,43,44),(21300,43,45),(5596,43,47),(12916,43,52),(22755,43,56),(0xa16d8,44,47),(0x103961,44,50),(0x76b79,44,51),(0x7e277,44,57),(0xd4439,44,58),(0x1f32c0,47,48),(0x4d502,47,49),(0x2244c3,47,53),(0x1ad60d,47,54),(0x23d1a,47,56),(0xc6596,50,51),(0x12b01f,50,53),(0x70ca0,50,57),(0x26a9de,51,53),(0x4acfe,53,57),(0x116a98,53,58),(0x4ba44,56,58),(0x88314,57,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1357,![1,-16,-40,0,-6,8,-12,19,-1,9,40,-16,-4]),(343,![4,15,-26,0,-39,14,40,-26,20,13,0,15,16])]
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
theorem conclusion : AffineWireTree.Solves t1092 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1092

namespace W113Vega13.C08.N1095
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1095
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1095.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x171244582d5abfd14af4,0x2001100111000,[.raw 2 0x3f5f57f 25 0x13b02143a283814310f2c012b2823101f1210220e1e0b6415]⟩,⟨2,0x551e88febaea7ff2934,0x1001200111000,[.raw 2 0x1f7f57f 24 0x13b0203c237122b172a05290526322101e61f321a088111]⟩,⟨2,0x9615d92f73e37622fc4,0x1001100211000,[.raw 2 0x1f5fd7f 29 0x13b02492b262a0dd623142005e41e141a0a160a1202e80e140d0ea115]⟩,⟨2,0x21fd3884f3492b681c0,0x1001010111200,[.raw 2 0x1f7757f 6 0x13302013602]⟩,⟨2,0x73abb9d571d0be79df6,0x1001010121100,[.raw 2 0x1f7775f 29 0x13302053919380f32052f012b02210a1f021e0c1d02100a0d1e0b3719]⟩,⟨2,0x45e7155608e1b9d890,0x110111201100,[.raw 2 0x35d5f5f 10 0x12f0207020606013902]⟩,⟨2,0x125453f17ecd117189b0,0x1001002110001,[.raw 2 0x1f7f5fd 8 0x12e020137020304]⟩,⟨2,0x2ffadd6039cdab0053a,0x110112001110,[.raw 2 0x35d7f57 8 0x137020304012e02]⟩,⟨2,0x69ac9ad7a3fec4f27d4,0x110110201100,[.raw 2 0x35d7f5f 10 0x12f020704012e020104]⟩,⟨2,0x2463b4c2c78d42e31fc,0x10110201110,[.raw 2 0x3dd7f57 8 0x12702012e020b04]⟩,⟨2,0x945f90aa60a9d60478a,0x1001010210011,[.raw 2 0x1f77df5 10 0x139020704012f020604]⟩,⟨2,0x7fbf091ed692d67fda4,0x110101021100,[.raw 2 0x35ddf5f 14 0x13b013a0137020b080139020704]⟩,⟨2,0x4efd27dfa951bff1eba,0x2010010001111,[.raw 2 0x3df7f55 10 0x12c0203040134020b04]⟩,⟨2,0x8113b243a407a1dacbe,0x1021011010011,[.raw 2 0x1f75df5 23 0x53b0a3a0537052c021d041902170414080d1913012f02]⟩,⟨2,0x1fe56977b0d4ffa260,0x110101020011,[.raw 2 0x35ddff5 29 0x53919380f32052f012b02210a1f021e0c1d02100a0d1e0b3719013302]⟩,⟨2,0xb2aaf80257bf8a12210,0x120100101100,[.raw 2 0x37df75f 23 0x12f02053b0a3a0537052c021d041902170414080d1913]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1095.length) := [(0x5c9738a3ddb4129d5908,3,15),(0x6a40c429cfeffdf1d000,3,16),(0x2678b1d42dbd0d58ba2,3,40),(0x36f19355de62c9f58914,9,25),(0x129297cca879ed1bb5c,9,41),(0x2d58ed78266db6997434,13,14),(0x3f297f3d0ab39a1705c,13,26),(0x19be4133587f4108c2c,13,33),(0x107bdc2c5658884671e,13,43),(0x3fa08190566ed2da884,14,35),(0xa31adf10369aaed250,14,38),(0x47495ce07bf143901e,14,43),(0x6f590d97d7cc590e7c0,14,47),(0x8f8b0de5828e5edc10e,14,51),(0x11cd5db128b1af986990,14,57),(0x8ed7fe9ba58d83e78e4,15,47),(0x14ecbcf6c8f99bcfa04,15,59),(0x345058ac8c5c46b3138,16,33),(0xf995d5da42dea23bf2,16,43),(0x1f7ef103cdc12ad9124,16,44),(0x5c3f0c06fd7b7aec184,17,17),(0x352db8fc5ac9c9fde48,17,35),(0xa7f62e72823873e927e,17,51),(0x235edb6ff6d43821158,17,56),(0x26afdb4348c671291934,17,57),(0xa792ca4a7415f897dca,17,59),(0x2bce26504109291000c,18,43),(0xdd124cf352565c1ecd2,18,49),(0x3a990d00e8a17ffa100,18,56),(0xf21ea47d6b945d78b50,19,59),(0x10dedb18467fdd130f2,20,43),(0x1b5f2b59525271b7d968,21,59),(0x1149e53a6a06903124c,22,43),(0x3e78f76d11b48d42134,22,44),(0x86a58e91ce075a6cda,24,51),(0x7a1778a501d5d277d54,25,25),(0x1190ed43b33a552f330,25,46),(0x1e19dbfbfc59f098ecce,26,44),(0x82770cb277d8b1fc160,26,49),(0x114807e11cbae3b255b4,26,51),(0x4a8cc1ded0a75b12af2,26,57),(0xa155c42bcc11edc438,26,59),(0x1524681a098f1e12e40,27,35),(0x30a9491d3a272762e026,27,55),(0x2394ebe52efe9326e3b0,28,55),(0x284f8a37879b8402040,29,32),(0xd58e6a1361b7105a36,29,43),(0x231136ed330ba1cd162,29,55),(0x1f7ef103cdc12ad9124,29,56),(0x1d79b463c07a12a46e,31,43),(0x84027908133ce9ddc7a,32,49),(0x690ac29b0f4b2568f1e,32,59),(0xad6ab167f781838c86,33,43),(0x46cdabff61de9300616,33,47),(0x7aa4be593c5fd6fc90,33,48),(0x19423753473f4a32dca8,33,58),(0x71fe1632e7733720f6c,33,59),(0x88af6b34ce8d7cd194c,35,42),(0x58b25289b59e37038c8,38,47),(0x431e2a923f861303015,38,51),(0xf6682ec21703c7f7c6,38,57),(0x36b1e5fa5b3d59cc226,38,58),(0x343c799bb7fe46b26,40,43),(0x6b7551378999de71be,40,49),(0x13b2d8b01d88be00ac4,40,58),(0x88aa1581571f7a626,41,57),(0x55a544d6eeb98b6eb5,41,58),(0xb371ddcdd4ea1079ea5,41,59),(0x354cfd49574ae8901bb,42,47),(0x2baf67bef04765b7b58,42,51),(0x1c228ff81960364657a,42,57),(0x2a433944744afa597f,42,59),(0xe124606dc03a95158,43,43),(0x3920102aa7dab4c6ba9,43,59),(0x12411307e2d3586c22f9,47,55),(0x9cd48fd1d8849bb145b,53,53)]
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
theorem conclusion : AffineWireTree.Solves t1095 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1095

namespace W113Vega13.C08.N1096
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1096
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1096.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x4a79d,0x1000100111200,[.raw 2 0x1fdf57f 8 0x13002013b020904]⟩,⟨2,0x1a7c1,0x110110201100,[.raw 2 0x35d7f5f 10 0x12f020704012e020104]⟩,⟨2,0x1e5ad,0x1001100111200,[.raw 2 0x1f5f57f 8 0x130020904013b02]⟩,⟨2,0x24291,0x1001010121100,[.raw 2 0x1f7775f 29 0x133020f3b05391938052f012b0221041f021e121d0810040d1e033719]⟩,⟨2,57911,0x110110201110,[.raw 2 0x35d7f57 8 0x127020b04012e02]⟩,⟨2,38847,0x110101020011,[.raw 2 0x35ddff5 29 0xf3b05391938052f012b0221041f021e121d0810040d1e033719013302]⟩,⟨2,75943,0x110112001110,[.raw 2 0x35d7f57 8 0x137020304012e02]⟩,⟨2,34270,0x1001102111000,[.raw 2 0x1f5f57f 6 0x12d02013b02]⟩,⟨2,19272,0x1101011010021,[.raw 2 0x1775dfd 6 0x13102013202]⟩,⟨2,17575,0x1021011010011,[.raw 2 0x1f75df5 21 0x53a052d052c021d02190214040d0a070f11012f02]⟩,⟨2,15763,0x2110010000111,[.raw 2 0x35f7fd5 8 0x12c020b04012d02]⟩,⟨2,54438,0x2101011010011,[.raw 2 0x3775df5 10 0x13102012f012d012c06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1096.length) := [(32040,0,0),(63876,0,1),(63816,0,2),(63750,0,3),(62400,0,4),(64210,0,5),(64204,0,6),(63784,0,7),(63707,0,8),(63101,0,9),(63472,0,10),(62953,0,11),(63155,0,12),(32198,1,1),(64036,1,2),(63632,1,3),(63460,1,4),(63320,1,5),(63572,1,6),(62772,1,7),(63067,1,8),(62583,1,9),(63700,1,10),(63511,1,11),(64493,1,12),(32208,2,2),(63614,2,3),(63550,2,4),(63318,2,5),(63634,2,6),(63217,2,7),(63627,2,8),(63193,2,9),(62542,2,10),(64165,2,11),(64031,2,12),(20404,2,47),(31781,3,3),(63777,3,4),(63553,3,5),(63601,3,6),(63575,3,7),(63582,3,8),(63565,3,9),(63597,3,10),(63598,3,11),(63553,3,12),(0xad0ab,3,13),(0x22c47e,3,15),(0x14e570,3,25),(0x43823,3,32),(0x194600,3,33),(0xdea263,3,35),(0x2bb7f,3,43),(0x3a0a0,3,50),(0xadde6,3,51),(0x10c0ab,3,55),(0x145551,3,56),(0x2d49d7,3,57),(0x133147,3,58),(32447,4,4),(62994,4,5),(62420,4,6),(64220,4,7),(64055,4,8),(63881,4,9),(64012,4,10),(64177,4,11),(64009,4,12),(43086,4,47),(32107,5,5),(64302,5,6),(63769,5,7),(63639,5,8),(63971,5,9),(63626,5,10),(63185,5,11),(62883,5,12),(32378,6,6),(63280,6,7),(63549,6,8),(64047,6,9),(63262,6,10),(63565,6,11),(63361,6,12),(32328,7,7),(64161,7,8),(0x6a1e7,7,9),(63464,7,10),(63339,7,11),(62530,7,12),(0x34861,7,29),(0x3cd65,7,44),(0x78cc9,7,50),(0xef756,7,58),(32048,8,8),(64188,8,9),(62875,8,10),(63976,8,11),(63050,8,12),(32925,9,9),(63075,9,10),(64710,9,11),(63254,9,12),(32934,10,10),(62397,10,11),(63923,10,12),(32595,11,11),(64364,11,12),(10396,11,29),(0x10f947,11,56),(0x73017,11,57),(32503,12,12),(19935,13,13),(62844,13,44),(0x2f537,13,57),(0x292bc,14,25),(0x686b5,15,47),(36367,16,47),(71902,16,51),(0x2904a,20,47),(91545,23,50),(0x3c8bc,24,24),(25782,25,29),(0x92e4b,25,50),(13452,29,40),(0xc6746,29,47),(5387,29,53),(0xe854b,29,56),(0xbe643,29,57),(0x1d030,30,50),(1154,32,47),(0x8eec5,33,47),(0x2a20aa,35,44),(0x4dec2e,35,53),(0x3458e5,35,56),(0x148c52,35,57),(0x514ce,36,58),(10773,38,57),(41620,40,51),(2658,40,58),(110,43,43),(17139,43,44),(23362,43,53),(0x1a0cb,43,56),(59109,43,57),(0x5c385,44,44),(0x96946,44,47),(0xa014b,44,51),(0x52a0a,44,55),(609,45,50),(0x30825,47,48),(0x9cf95,47,55),(0x103ab7,49,56),(0x47bbd,50,53),(0xe4ff4,50,56),(0x1f0cf8,51,56),(0x15aabf,51,57),(0x45f42,53,58),(0xcf49c,55,57),(0xfccd8,56,56),(66904,56,57),(0x1fd34,56,58),(82777,57,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(799,![26,-18,-14,0,-31,30,26,19,6,9,-2,-29,-40]),(502,![13,20,28,0,-36,5,30,-28,-3,-3,-40,21,15]),(84,![22,1,21,0,19,-13,-24,19,14,-40,-38,-10,-21]),(291,![13,21,-3,0,-12,-1,0,-16,-20,-40,30,-29,10]),(0x1bbbd,![3,1,-2,0,2,1,-2,-4,0,1,0,0,-2])]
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
theorem conclusion : AffineWireTree.Solves t1096 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1096

namespace W113Vega13.C08.N1099
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1099
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1099.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x930f5981808a2801adb9a,0x1000100121100,[.raw 2 0x1fdf75f 10 0x13002013c0209020706]⟩,⟨2,0x8ecca2a0d606f7871cf7a,0x1001010121100,[.raw 2 0x1f7775f 21 0x13302193c1938012b01290a210a1f141d0a106411]⟩,⟨2,0x14eea6b8957f6ca8ef0628,0x1001010111200,[.raw 2 0x1f7757f 6 0x13302013602]⟩,⟨2,0xfec5c332a45ffbaa3ec00,0x2110010000111,[.raw 2 0x35f7fd5 10 0x131012f012c06012d02]⟩,⟨2,0xb094d8659a1fa566fee2c,0x110112001110,[.raw 2 0x35d7f57 8 0x137020304012e02]⟩,⟨2,0x852a848b81857876b72e,0x110110001112,[.raw 2 0x35d7f57 27 0x193a14331e2f192c012b161f0a1d021a0218020d32033717012e02]⟩,⟨2,0x91950afb035e43b205f9e,0x110112000110,[.raw 2 0x35d7fd7 8 0x13702012e020304]⟩,⟨2,0x642c96e3d7f9676f3ac24,0x2010010001111,[.raw 2 0x3df7f55 12 0x12c020304013c0135012d06]⟩,⟨2,0x841b0e0d9a7d5dcc36252,0x1000110121100,[.raw 2 0x1fd775f 23 0x1e381933012b0c1f021a0c180a10020f3c11013c020904]⟩,⟨2,0x1f5e0b0b5c57382096df6c,0x1001102110000,[.raw 2 0x1f5f5ff 6 0x13402013b02]⟩,⟨2,0x35f85e7727227b863cd6c,0x2101101110000,[.raw 2 0x375d5ff 12 0x13c0135012d06012c020304]⟩,⟨2,0x56ff4db9496a805370ab4,0x110101020011,[.raw 2 0x35ddff5 21 0x193c1938012b01290a210a1f141d0a106411013302]⟩,⟨2,0x492ea99e3170895c62326,0x110111001120,[.raw 2 0x35d5f5f 8 0x137020304013902]⟩,⟨2,0x3fc3b34968164210e4946,0x110110200110,[.raw 2 0x35d7fd7 10 0x137022204012e020304]⟩,⟨2,0x8bb8f3232112ea5bd55d2,0x120001010011,[.raw 2 0x37fddf5 14 0x13c02012f012d012c020902070a]⟩,⟨2,0xbe3fb6d17c4a5155e64d0,0x111001020011,[.raw 2 0x357dff5 23 0x13c0209041e381933012b0c1f021a0c180a10020f3c11]⟩,⟨2,0x2c2603b7e08b71ad9b9fe,0x1020110100100,[.raw 2 0x1fd77df 16 0x134012f012c020708013c0209020306]⟩,⟨2,0x535029ee939d2a74789de,0x210100101100,[.raw 2 0x3ddf75f 6 0x12f02013102]⟩,⟨2,0x1f3deae0d5176484142e6,0x121101111000,[.raw 2 0x375d57f 14 0x13c012f012d020902070a012c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1099.length) := [(0x64a2df3c95c579634c55d0,3,13),(0xc0b471e41763a6a608078,3,15),(0x3a557918420b497405f9c,3,38),(0xe89349415d3368799fa28,3,43),(0x7039ea0f5c612eb9035e,7,43),(0x10e893335893ace725a144,9,40),(0x502f7d7fa9e63c612bb68c,13,60),(0x21b815595ef0372cc5904,14,14),(0x31c2ff89d5d404f08e8fce,14,44),(0xcdb831e2ef45292a37eba,14,47),(0x4018c80b6e3d9d9f4e40e8,14,51),(0x28085de38fa89f697d62ae,14,57),(0x239c3aedd650ed7d76dbb0,14,58),(0x34b8ed2b8ab55ab157fe20,14,60),(0x9560a7624185de7fb490e,15,47),(0x533c27a43b977022be5ee,16,44),(0x50d52ed67a12bb737f71f0,16,47),(0xe3e7ad345c08a850c07a0,17,17),(0x1f2c14a9240df7d4359b46,17,47),(0x118ac36508efd46568541a,17,51),(0xb6a7ea71adc866461fff8,17,56),(0x1d49bb76a876d93b92ccd8,17,58),(0x2686772ae4989322660c70,17,60),(0x2628ddc915b6759e2efa1a,18,56),(0x1a6a36cf503f5bb13ce05c,18,60),(0x3d55e671c1c23583407fcc,19,47),(0xa2a8e864e6c5e4ab1a2b1c,20,35),(0x670288c161929e89b95d0,20,47),(0x132cea9ed6004562915784,21,58),(0x78109fdd58a3dbf8b12c,22,44),(0x121d25af40124847b571c,23,25),(0x174d88d6038137f2b44d90,24,25),(0x1c8bd5c57ff6a68b7549a0,24,35),(0x1eff810ab89ab572f2afc4,24,51),(0x4ec6f1526f7f91e32996,25,40),(0x11036f24e5076209bc5606,26,51),(0x2864f1a9433b1af395fc4a,27,50),(0x39e314531a167b1c75c14,27,55),(0x5dc201d1f15a7375622834,29,35),(0x39a371c10a9b4a353bd0,29,58),(0x77b693dfedd91821e85ba,30,50),(0x682aa55b58b371d3e0da0,31,31),(0x15ce262f44d46b4dc6bd8e,33,47),(0x18532afcfe1a2b855dcd50,33,60),(0x33ee8a0e5110d7725ac74,35,40),(0x231f183cb86861af2ddca,35,43),(0x3a11b86098e945aa9af8e,38,44),(0x3baef0615a7d2effd4c41,38,58),(0x1253851699c05ec6be5de,39,43),(0x4f4e68b8debd9d6b620,40,40),(0x3ca1bc8c9605e00e2c93,40,43),(0x1ff4cfff0bc98c672fe2f,40,44),(0x2d5ba36435b1b81e4206a,40,46),(0x482344d1b5cf69914d966,40,50),(0x17c821724f288346f1d1,42,47),(0x288d3954d74ac218df1ed,42,56),(0xa6ca36b7893dafdd2eca3,43,47),(0x4425e7784f7d27af02b30,43,56),(0x2297a599de23dc23e3bac,43,58),(0x4f22c5b6bd45c4bc8dfa0,44,44),(0x2796529869764bd730056a,44,47),(0x45b1e741888ecb554e863c,46,52),(0x3e3f7f4cd56fe9f4a04a07,46,56),(0x43a529685db48b3a058f78,46,58),(0x28f27fda38c331859abaaf,48,48),(0x5c4acb83964789cbc439dd,48,51),(0x3f28211f9d9ddd8c7db525,50,55),(0x33a8fb576b78a9dfd32d35,50,56),(0x2bdbb8d9589eb4fe6f4719,51,51),(0x2e3fb8b44c83f6dcc299e8,56,57),(0xa1f19a0f01ea4a8d71b41a,57,57),(0x44710e8e105dc02f3aca19,57,58),(0xbbdf714605a6ba9a914359,57,60)]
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
theorem conclusion : AffineWireTree.Solves t1099 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1099

namespace W113Vega13.C08.N1100
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1100
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1100.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x331db,0x1001010121100,[.raw 2 0x1f7775f 22 0x1330201963b019638062b01290a21781d3c1002c50f]⟩,⟨2,0x1fe51,0x1001010111200,[.raw 2 0x1f7757f 6 0x13302013602]⟩,⟨2,3661,0x1001210101100,[.raw 2 0x1f7775f 22 0x13c0201963b019638062b01290a21781d3c1002c50f]⟩,⟨2,0x1f8d3,0x1001102110000,[.raw 2 0x1f5f5ff 6 0x13402013b02]⟩,⟨2,66025,0x2110010000111,[.raw 2 0x35f7fd5 10 0x131012f012c06012d02]⟩,⟨2,39987,0x2110010001111,[.raw 2 0x35f7f55 12 0x131012f012c020308013402]⟩,⟨2,56034,0x2010010001111,[.raw 2 0x3df7f55 12 0x12c02030401340131012f06]⟩,⟨2,77195,0x110110201100,[.raw 2 0x35d7f5f 27 0x12f0207040a3b0f3905380532052e052d021d04190211020e1915]⟩,⟨2,33551,0x2101101110000,[.raw 2 0x375d5ff 12 0x1340131012f06012c020304]⟩,⟨2,16987,0x2101101111000,[.raw 2 0x375d57f 10 0x131012f012d06012c02]⟩,⟨2,0x27280,0x210100101100,[.raw 2 0x3ddf75f 6 0x12f02013102]⟩,⟨2,76930,0x110201010011,[.raw 2 0x35fddf5 22 0x1963b019638062b01290a21781d3c1002c50f013c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1100.length) := [(4357,0,0),(10079,0,1),(10094,0,2),(9035,0,3),(8882,0,4),(8996,0,5),(9119,0,6),(8868,0,7),(8914,0,8),(8868,0,9),(8767,0,10),(9207,0,11),(9092,0,12),(4086,1,1),(7975,1,2),(8982,1,3),(9599,1,4),(9137,1,5),(8822,1,6),(9401,1,7),(9271,1,8),(9465,1,9),(9742,1,10),(8430,1,11),(8729,1,12),(3885,2,2),(9006,2,3),(9506,2,4),(9171,2,5),(8781,2,6),(9526,2,7),(9385,2,8),(9564,2,9),(9931,2,10),(8243,2,11),(8654,2,12),(4598,3,3),(9062,3,4),(9225,3,5),(9245,3,6),(9242,3,7),(9230,3,8),(9224,3,9),(9255,3,10),(9261,3,11),(9232,3,12),(0xe8448,3,15),(0x1cbca,3,21),(0x33a2d,3,32),(0x119705,3,33),(40653,3,41),(63213,3,43),(0x2e336,3,48),(0xe8f05,3,49),(0x16d26e,3,55),(0x227af9,3,57),(4344,4,4),(9071,4,5),(8975,4,6),(9134,4,7),(9133,4,8),(9192,4,9),(9297,4,10),(8753,4,11),(8924,4,12),(4613,5,5),(9301,5,6),(9195,5,7),(9189,5,8),(9160,5,9),(9081,5,10),(9359,5,11),(9287,5,12),(4591,6,6),(9353,6,7),(9321,6,8),(9375,6,9),(9422,6,10),(9064,6,11),(9129,6,12),(4518,7,7),(9075,7,8),(8974,7,9),(8791,7,10),(9605,7,11),(9404,7,12),(4553,8,8),(9038,8,9),(8915,8,10),(9529,8,11),(9361,8,12),(4465,9,9),(8733,9,10),(9675,9,11),(9454,9,12),(0x24768,9,44),(4226,10,10),(9980,10,11),(9609,10,12),(4348,11,11),(8999,11,12),(0x4b08b,11,44),(0x2801eb,11,47),(4585,12,12),(49017,13,44),(0x7888f,13,57),(0x39831,14,35),(28648,14,44),(0x79fca,14,51),(0x28857,14,58),(34586,15,44),(22550,15,47),(41215,16,44),(0x34e31,16,47),(0x2ac8c,17,35),(0x9f58c,17,56),(0x3fea5,17,58),(31487,18,56),(31909,24,44),(2534,25,50),(79123,25,56),(0x20954,26,56),(0x27d11,27,56),(0x60b97,29,35),(0x36389,29,44),(0x2b880,29,47),(0x49824,29,58),(0x22363,31,44),(0x2bd28,31,56),(0x3ec3f,33,47),(69128,35,43),(70763,35,46),(0x2c705a,35,50),(0x351829,35,60),(10122,38,51),(0x150799,39,60),(248,40,43),(14126,40,60),(44165,43,45),(15676,43,46),(45266,43,47),(25155,43,50),(30253,43,56),(73232,43,57),(15540,43,58),(0x77b4c,44,44),(0xa499c,44,47),(0x2d147,44,51),(80074,44,55),(0x64fca,46,50),(86353,46,56),(0x8e348,46,58),(0x24c09,47,48),(6295,47,53),(0x20230,47,55),(0x523cf,47,58),(0x74c0d,50,50),(0xcd5fc,50,56),(0x9f773,50,58),(73182,50,60),(0x11fa53,51,51),(0xe4578,51,60),(0x7f32d,55,57),(0xc1f9b,56,57),(0xf5df1,56,60),(0xa02f5,57,58),(0x841f7,58,60)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(420,![11,-31,-40,0,-12,6,-9,19,14,22,36,-30,-14]),(254,![13,3,8,0,-15,26,18,17,4,-5,-33,-14,-40]),(36009,![1,-3,3,0,2,1,-4,2,-4,3,-1,1,-1])]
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
theorem conclusion : AffineWireTree.Solves t1100 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1100

namespace W113Vega13.C08.N1101
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1101
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1101.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x1cf7698fcac91c644f34,0x2001100110000,[.raw 2 0x3f5f5ff 28 0x13b0228381431232c012b28230820101f0a10220e1e0b01f0036417]⟩,⟨2,0x20c0b2378588c4c5eef8,0x2001100111000,[.raw 2 0x3f5f57f 29 0x13b02030428381431232c012b28230820101f0a10220e1e0b28036417]⟩,⟨2,0x1701d2dd5f9432f4754c,0x1001200110000,[.raw 2 0x1f7f5ff 29 0x13b02022a0129022801261e2101841f0a1e1e1a0a140a110a0d02ca17]⟩,⟨2,0xbe5d7df29f3f7cb1b88,0x1001100210000,[.raw 2 0x1f5fdff 27 0x13b02032b01dc230a202c1f321e0a1a14161412140e0a0d01b915]⟩,⟨2,0x2201dada13cbe04acf5c,0x1001010121100,[.raw 2 0x1f7775f 29 0x13302053919380f32052f012b02210a1f021e0c1d02100a0d1e0b3719]⟩,⟨2,0x551ed985b63aba37e0,0x2010010000111,[.raw 2 0x3df7fd5 8 0x12c02012d020b04]⟩,⟨2,0x1e7ec9e2c42d536b4f5c,0x2010010001111,[.raw 2 0x3df7f55 10 0x12c0203040134020b04]⟩,⟨2,0xc736ed3f8856ca45964,0x1001011210011,[.raw 2 0x1f75df5 23 0x1290521051e0a1a2019051705150511050d6913012f02]⟩,⟨2,0x914b4056fd6a20c4b34,0x1001010210011,[.raw 2 0x1f77df5 28 0x643a32393233062b012932270a1a28191416140d029315012f020604]⟩,⟨2,0x5f4c0926045a0d3d25c,0x1201011010011,[.raw 2 0x1f75df5 6 0x13102012f02]⟩,⟨2,0x228cc5c34dabdd4ca7c,0x1001000110021,[.raw 2 0x1f7f5fd 8 0x139020137020304]⟩,⟨2,0x2f09891a6532f6fb6fc0,0x1001002110001,[.raw 2 0x1f7f5fd 8 0x12e020137020304]⟩,⟨2,0xf51017f3fb59e9e830,0x1001200110001,[.raw 2 0x1f7f5fd 21 0x413b022b012a081f081602140a12460f0137020304]⟩,⟨2,0x4c506ee63157471718,0x110112001110,[.raw 2 0x35d7f57 8 0x137020304012e02]⟩,⟨2,0x40f0fc375ec4b00e658,0x110211001110,[.raw 2 0x35f5f57 21 0x137020304413b022b012a081f081602140a12460f]⟩,⟨2,0x2ac61fb3e8e3c57c9d8,0x110110201100,[.raw 2 0x35d7f5f 10 0x12f020704012e020104]⟩,⟨2,0x6f7687e44888555a834,0x110111200100,[.raw 2 0x35d5fdf 14 0x137012f012e0207080139020304]⟩,⟨2,0x2c5711fba064a3742c08,0x210100101100,[.raw 2 0x3ddf75f 6 0x12f02013102]⟩,⟨2,0x2a8d076a51db4e46bdc,0x1001010211100,[.raw 2 0x1f77d5f 34 0x1330201963a7d3832327d2f01962e642c012b012802de236e1f5a1d01960301fa19]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1101.length) := [(0x68dd818a15dfc2ac9b8,3,13),(0x218d9eee3730f8f7b420,3,38),(0x561f016336b102bc83ec,3,41),(0x79275679107a193ec7b8,13,14),(0x49288bbd549bbb9f018,13,29),(0x30d391a183806aad5f2,13,43),(0x20d34709eb510ba245b8,13,50),(0x2adce294835f8914e890,13,57),(0xca4bf5af416c7285800,14,35),(0x212ca9c2cd57bc628cc,14,40),(0x28c8e20f3a4bfa6,14,43),(0xc4194b140817a7e89a0,14,47),(0x18ed0aa29735d321b1e8,14,51),(0x6adef7e34a63bb3a00,15,43),(0x1a1b1afa14f27150afc4,15,50),(0x13a36d287bad0ca3425c,15,51),(0x25e7c05de2595af94e0,16,43),(0xdd98648d470f6d22624,16,44),(0x1458bacfe43280296d8,17,17),(0x5a4e8000f0f1f9f833a0,17,35),(0x4c958b86e537955e37b4,17,48),(0x21a266866ab178e48eec,17,49),(0x12170d572751383a6810,17,56),(0x5a8b5fe8fc3aaf939f6c,17,57),(0x3f54c71951bb61e5f5a,18,43),(0x4621343305747622de4,18,49),(0x9d6edfc594dc7d652e8,19,59),(0x22d2ddc3e7c403feac68,20,35),(0x49d9e6b96b8c7f42f5a,20,43),(0x2c831fb056337f9974f0,20,50),(0x5aa2e415e98e20e7e5c,21,51),(0x22e378c8f5be32ca63d0,22,35),(0x10b793b98e906a50020,22,43),(0x27683db5fc3352a65a54,22,44),(0x1055e933079e68ebd634,22,51),(0xae2f9ad387cdb6a0958,24,25),(0x12a3b1e60469984c06e0,25,25),(0x124abee82f08628cd938,25,27),(0x2585c5f18f203f0db4ec,26,44),(0x2ceccaa6a871209ca4cc,26,51),(0x11c72b073685475b47b8,26,57),(0x2c9b3c7634cbb41c00,27,30),(0x7e6988e7623e0d41aae0,27,55),(0xf4fb9e526f212cf6f88,27,58),(0x333378770ddec16e261c,28,55),(0xb8554b7853c0d30a690,29,29),(0x94cf5c645af21053e58,29,32),(0x2bc975ff7b7fbb5ac,29,38),(0xdaa536071a10640e3c,29,43),(0x2fc4435798e368f60518,29,56),(0x3bbb403d5f4eeb70cc0,30,31),(0x197c1f358dd08ff5fc8,31,31),(0x21471c2a147c4ea9ab68,31,55),(0x42f397d17013776cda00,33,35),(0x343df4b9b7bdc6c9d90,33,43),(0x31a4ba408d27cbb1084,33,44),(0x202b4e885669b8a398b0,35,42),(0x8ed7009926ffcb6d910,38,47),(0x93911e1144e3c8b4d8,38,50),(0xf5f92396c4e0d0ef734,38,51),(0x83b0a6abff657e4830,40,43),(0x2566d84cb8d6bbf5a7c,40,55),(0x308cb41ce6435fc699,41,43),(0x3be8c13e11f0152c494,41,50),(0x18ee37d5ae78ee630e82,41,59),(0x6158e7b2869648d247e,42,51),(0x153231d74cb58b2728d2,42,59),(0x358d4b1183df5dcf7d0,43,44),(0x7c4dcf8de8fbd5d0a4d,43,59),(0x1ed23714624c2c57b2a2,47,55),(0xcc98729ea66cae99c5e,48,48),(0x430a7813069773f70348,53,58),(0x584222d8e4a547d8a2e,58,58)]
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
theorem conclusion : AffineWireTree.Solves t1101 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1101

namespace W113Vega13.C08.N1104
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1104
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1104.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,77261,0x1000100121100,[.raw 2 0x1fdf75f 16 0x130020137013501340131012f02070c]⟩,⟨2,0x259c4,0x1000100111200,[.raw 2 0x1fdf57f 8 0x130020137020604]⟩,⟨2,34915,0x1000110121100,[.raw 2 0x1fd775f 16 0x1300207040137013501340131012f0a]⟩,⟨2,68978,0x110110201110,[.raw 2 0x35d7f57 10 0x131012f012706012e02]⟩,⟨2,77347,0x110110201100,[.raw 2 0x35d7f5f 10 0x12f020704012e020104]⟩,⟨2,6017,0x1101011010021,[.raw 2 0x1775dfd 6 0x13102013202]⟩,⟨2,89735,0x1101001210001,[.raw 2 0x177ddfd 10 0x131012f012e06012702]⟩,⟨2,33890,0x2110010000111,[.raw 2 0x35f7fd5 10 0x131012f012c06012d02]⟩,⟨2,72926,0x110101020011,[.raw 2 0x35ddff5 21 0x5350a310a2f052c14240220061d02191411013302]⟩,⟨2,30211,0x1201011010011,[.raw 2 0x1f75df5 6 0x13102012f02]⟩,⟨2,26212,0x111011020011,[.raw 2 0x3575ff5 16 0x137013501340131012f02070c013002]⟩,⟨2,41419,0x1020110101100,[.raw 2 0x1fd775f 20 0x12f012d012c0207080137013501340131012f0a]⟩,⟨2,48272,0x110110001112,[.raw 2 0x35d7f57 10 0x1370224020306012e02]⟩,⟨2,48417,0x1001001210011,[.raw 2 0x1f7ddf5 10 0x12e020104012f020704]⟩,⟨2,31120,0x1021001010011,[.raw 2 0x1f7ddf5 14 0x13701350134020c08012f020704]⟩,⟨2,32899,0x1001201111000,[.raw 2 0x1f7d57f 8 0x12d020137022404]⟩,⟨2,58912,0x110210001111,[.raw 2 0x35f7f55 10 0x1370224020306013402]⟩,⟨2,52099,0x110210000111,[.raw 2 0x35f7fd5 8 0x137022404012d02]⟩,⟨2,15319,0x1020110100100,[.raw 2 0x1fd77df 18 0x134012f012c02070801350131012f020908]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1104.length) := [(26078,0,0),(53220,0,1),(52845,0,2),(51985,0,3),(51617,0,4),(50599,0,5),(52326,0,6),(51346,0,7),(51917,0,8),(52141,0,9),(52507,0,10),(52750,0,11),(51583,0,12),(26203,1,1),(50827,1,2),(51701,1,3),(51475,1,4),(52701,1,5),(51126,1,6),(53214,1,7),(50763,1,8),(51365,1,9),(53043,1,10),(52366,1,11),(51441,1,12),(25280,2,2),(51949,2,3),(52384,2,4),(52962,2,5),(51103,2,6),(53169,2,7),(51302,2,8),(51272,2,9),(52582,2,10),(51483,2,11),(51922,2,12),(26058,3,3),(52060,3,4),(51943,3,5),(52076,3,6),(52045,3,7),(52132,3,8),(52080,3,9),(52095,3,10),(52063,3,11),(52066,3,12),(0x5981e,3,13),(0x4b9f7,3,21),(0x76e43,3,32),(0x7641a,3,35),(35439,3,38),(0x33a36,3,44),(0x1c506,3,46),(0x2b1f38,3,51),(0xf4937,3,53),(25903,4,4),(52686,4,5),(52445,4,6),(51985,4,7),(52304,4,8),(52352,4,9),(51182,4,10),(51357,4,11),(52028,4,12),(26072,5,5),(52061,5,6),(51113,5,7),(52878,5,8),(52194,5,9),(50802,5,10),(51729,5,11),(52982,5,12),(25706,6,6),(52600,6,7),(51711,6,8),(51515,6,9),(52693,6,10),(51792,6,11),(52069,6,12),(25482,7,7),(52581,7,8),(52481,7,9),(51569,7,10),(52600,7,11),(52259,7,12),(0x1a9f3,7,50),(26022,8,8),(51836,8,9),(51958,8,10),(51429,8,11),(52240,8,12),(25829,9,9),(52494,9,10),(51921,9,11),(52180,9,12),(0x3258f,9,52),(26317,10,10),(53117,10,11),(51352,10,12),(26390,11,11),(51489,11,12),(0x10097d,11,44),(0x1c2889,11,47),(0x292ca5,11,48),(0x20a052,11,49),(26169,12,12),(0x3f9f3,16,44),(0x7a3e7,16,47),(36697,16,51),(0x333bf,16,53),(93436,16,55),(92756,17,45),(59149,17,47),(83454,17,52),(96516,17,54),(0x61e3b,18,49),(12694,18,53),(0x1db8c,20,53),(0x4c0f3,20,55),(0x1a7a1,24,24),(10531,24,40),(12285,24,44),(40235,24,46),(0x2b7ea,24,47),(15594,24,51),(79693,24,52),(0x2f5b9,25,44),(0x251e9,25,55),(41924,29,29),(0x9412f,29,47),(0x223c7,29,53),(0x195cd,30,50),(0x4acb5,31,47),(0x628f7,31,55),(0x75711,34,44),(0x5751c,34,53),(0x9ab45,36,51),(0x201b8f,36,53),(0x1982af,36,55),(0x5095d,37,55),(11906,38,47),(319,40,43),(3753,40,44),(4282,40,53),(9204,43,45),(4198,43,54),(0x30214,44,44),(0x7c7d7,44,49),(0x11db3e,44,51),(0x22697,45,46),(0x774ec,45,55),(0x44c6b,46,54),(0x89fca,47,47),(0x111a7f,47,48),(0xf924f,47,54),(0x8cb39,49,55),(67516,52,52),(0x10f30c,53,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(516,![19,-33,-40,0,-1,30,-24,38,-21,-17,20,-12,-5]),(72275,![4,-1,0,0,1,1,-2,-4,-3,0,-2,2,1]),(431,![13,-9,7,2,-40,28,34,10,-1,28,-19,-1,-21]),(399,![13,-40,-3,9,11,-28,18,-10,9,6,8,-6,-8]),(2453,![31,28,-5,0,-24,-32,1,6,-20,0,40,36,-24])]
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
theorem conclusion : AffineWireTree.Solves t1104 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1104

namespace W113Vega13.C08.N1107
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1107
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1107.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x8c2566e0ccaaf19e88ee50,0x1001200111000,[.raw 2 0x1f7f57f 23 0x139021931192c012b012a32240a200a1f0a1e141b6413]⟩,⟨2,0x6c7d64dac47c9dfd2f8ff4,0x2001100111000,[.raw 2 0x3f5f57f 19 0x1390214370f2c012b081e0210120e1e0b280f]⟩,⟨2,0x1f21728722ad3d9b6c04de,0x1001010121100,[.raw 2 0x1f7775f 21 0x1330214370f2c012b081e101d0210020e1e0b2811]⟩,⟨2,0xca016c0ff1efa21694e1c,0x1001100211000,[.raw 2 0x1f5fd7f 29 0x13902492b262a0dd623142005e41e141a0a160a1202e80e140d0ea115]⟩,⟨2,0x4cbcd0567f1c268fb7daaa,0x110100201100,[.raw 2 0x35dff5f 26 0x12f02012901260a210a1e141a40190a170a150a130a0d01d215]⟩,⟨2,0x1a03cf28f42ab4f4f00bee,0x1001001210001,[.raw 2 0x1f7ddfd 8 0x12e020127020b04]⟩,⟨2,0x18d50d80053dd263ff97f6,0x1001001210011,[.raw 2 0x1f7ddf5 12 0x1320131012e06012f020704]⟩,⟨2,0x2a9cb8328e37bbabccc0c,0x120110101100,[.raw 2 0x37d775f 25 0x12f020704053905380537052e052c041d0216020e020d0f13]⟩,⟨2,0x33655823696b076b42090e,0x10110201110,[.raw 2 0x3dd7f57 8 0x12702012e020b04]⟩,⟨2,0x13c181dd76a411c637902a,0x1020010000111,[.raw 2 0x1ff7fd5 16 0x12c0201350134012f020b020902070c]⟩,⟨2,0xb65e0b2fa4aca35bc72b4,0x120100101100,[.raw 2 0x37df75f 32 0x12f022d380a350534322c0128121d021b0a190c1812170a150a142a0d019b1b]⟩,⟨2,0x5e6216ff28223a4caded30,0x110101020011,[.raw 2 0x35ddff5 21 0x14370f2c012b081e101d0210020e1e0b2811013302]⟩,⟨2,0x25af07dbc6ea16f7ef56a6,0x1001211010011,[.raw 2 0x1f75df5 21 0x53905340531052c041f021d021902180a11012f02]⟩,⟨2,0x34c987b2407f07566a5c3e,0x1101011020011,[.raw 2 0x1775ff5 11 0x131021932012b01261907]⟩,⟨2,0x3f42f7b1cb7f9dec7ce38,0x1021001010011,[.raw 2 0x1f7ddf5 25 0x53905380537052e052c041d0216020e020d0f13012f020704]⟩,⟨2,0x12e8ed564a9abbe260f28a,0x110211000111,[.raw 2 0x35f5fd5 23 0x1931192c012b012a32240a200a1f0a1e141b6413013902]⟩,⟨2,0x205e80beaf62bdf423e344,0x2110011000111,[.raw 2 0x35f5fd5 19 0x14370f2c012b081e0210120e1e0b280f013902]⟩,⟨2,0xbca0a7571191681099b2,0x10011020111,[.raw 2 0x3df5fd5 33 0x2f73802c52c1c2b0d260a1f01821e01961b0196190a15140f05d5150139020b04]⟩,⟨2,0x41167deda870b9ed19bbd4,0x1020110100100,[.raw 2 0x1fd77df 16 0x134012f012c0207080135020b020906]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1107.length) := [(0x894d07b418002809f1f67c,3,15),(0x859be5db129a34dbd738,3,41),(0xba8a18409cf4f874d5f42,3,43),(0x32f8eee97f1812ffd89e30,9,38),(0x14a6afc3b93690b5a72ab0,13,14),(0x34cdd7a7026e3dd7316c38,13,31),(0x8093cf99301ecc7708a27c,13,44),(0x15b795139ecff9d8a6440,14,43),(0xc5117411f41ed485dd35b4,14,49),(0xedc0726425bdecfa30886,14,51),(0x3304568cf19f5d0736e524,14,53),(0x2d158f417b4ba62b53830,16,16),(0x3304568cf19f5d0736e524,16,44),(0x1bb78d0e12d2e19a328460,17,17),(0x1e549310234628e5bfa7290,17,35),(0x27b4b54494a2e6764e12c,17,43),(0x1385783a0cb45e9e72fa98,18,25),(0xa453fb85d60263173ce16,18,43),(0x641d621721befc80dbd744,18,49),(0xa3f5ce5d08152c0688121e,18,55),(0xe48c9287e5f0982fc900c,18,56),(0x8c389e3fb7bc10e208bc,22,43),(0x51564cacfd61dabaac351a,22,44),(0x398b71501f07aa4fe3e42c,22,49),(0x62627d32cf4949d496dc04,24,24),(0x111f6430049941063d0e786,24,46),(0x6f6a6fb2d33c8a2dc08aaa,24,47),(0x7ee4a6266f0b9a5e120ab8,25,25),(0xcdf9df528f75d060fa073c,25,27),(0x71a52c59d02de03a9ca1e8,25,46),(0x10c68452c5b9b0b63e74540,26,35),(0xbf4a2f59ec97d3dddcde,26,43),(0x12fbf0b1390c987181b9bbe,26,44),(0x106679f6ad63a18f3d626e0,26,49),(0xa33ec658249a5b3909e666,26,55),(0x1151542cfa3833f448e070,27,27),(0x3ff78847a1f1cf3d458380,27,29),(0x72d3189294c187db946394,27,46),(0x11f6ec8080aa883fec1a04,27,47),(0x510f47ebc9df8860205726,27,52),(0x7def948154425419f7a26,28,43),(0x412da78ec33e4e35e2a034,29,29),(0x56a584b70ecf18739a6d10,29,56),(0xd35f9883614bfbc03dd91c,30,31),(0x525c38b58cea607418,30,43),(0xcd0ae643fa473866eaca8,31,32),(0x1b3ad940db482a83e4616a4,31,35),(0xbd83c18c67281d661e7c,31,40),(0x12e9964ca2ded33629533c,31,43),(0x42b1235c0af20c588b3268,31,47),(0xf4cb47f3e18e121e4c15de,33,47),(0xad4b10680db753cb0942e6,33,56),(0x2b635b8940d559b1b07afe,35,42),(0x10bb5104482c3b7413bb4,38,43),(0x260e7d3794b26f57883f64,38,47),(0x8e4dfe72210c846f81aec,38,51),(0xc9c1e7c329130c646fb38,40,44),(0x2dbfe1e07f5f8a46becee,40,53),(0x5ebd57a2820defe06e11a,40,56),(0x1d4df861f2f5ee3cff8bb4,41,47),(0x3e7197d4bf0fad436eae2,41,53),(0xda1a938123e4c4ee47ccd,41,57),(0x2eb57ba5a18dafffbd8e02,42,47),(0xa8c12d329ef07e053d257,42,53),(0x153f50a76d1340ba89d6a5,42,56),(0x1e592d1a27f96bcf6877f5,42,57),(0x129cbfae98bfc8ce1f56e6,43,47),(0x3fe6b2fa0876a157d5ab1,43,49),(0x97c7d5aa5d9af13ed3b55,43,51),(0x8b53fe15eb9ff8d72a6a6c,48,57),(0xcc5ed191ac1e1bc82a3aa9,53,53),(0x127a1b7a163b79fcc9e7c58,53,55),(0x180c3bcb6855bdb42bc05a9,55,57)]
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
theorem conclusion : AffineWireTree.Solves t1107 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1107

namespace W113Vega13.C08.N1108
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1108
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1108.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x1f12a,0x1001100111200,[.raw 2 0x1f5f57f 8 0x130020904013902]⟩,⟨2,0x1f464,0x1000100111200,[.raw 2 0x1fdf57f 8 0x130020139020904]⟩,⟨2,28558,0x1001102111000,[.raw 2 0x1f5f57f 6 0x12d02013902]⟩,⟨2,0x1c6a0,0x110110201100,[.raw 2 0x35d7f5f 12 0x12f02070401320131012e06]⟩,⟨2,0x1baec,0x110101020011,[.raw 2 0x35ddff5 22 0x19639019637062b01290a21781d3c1002c50f013302]⟩,⟨2,87427,0x110110201110,[.raw 2 0x35d7f57 8 0x127020b04012e02]⟩,⟨2,9385,0x1001010121100,[.raw 2 0x1f7775f 22 0x13302019639019637062b01290a21781d3c1002c50f]⟩,⟨2,26387,0x1001110120100,[.raw 2 0x1f577df 21 0xa390a34052c0a22021d08180a0b0f0f0135020b04]⟩,⟨2,72074,0x1001001210011,[.raw 2 0x1f7ddf5 12 0x1320131012e06012f020704]⟩,⟨2,63449,0x1101001210001,[.raw 2 0x177ddfd 8 0x12e020b04012702]⟩,⟨2,33261,0x110011000211,[.raw 2 0x35f5ff5 8 0x139020130020904]⟩,⟨2,7055,0x2110010000111,[.raw 2 0x35f7fd5 8 0x12c020b04012d02]⟩,⟨2,27533,0x120110101100,[.raw 2 0x37d775f 16 0x12f02070401350134012c020b02090a]⟩,⟨2,0x18879,0x110012000111,[.raw 2 0x35f7fd5 6 0x13902012d02]⟩,⟨2,59253,0x1020110100100,[.raw 2 0x1fd77df 16 0x134012f012c0207080135020b020906]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1108.length) := [(19519,0,0),(40691,0,1),(40287,0,2),(39946,0,3),(39788,0,4),(39528,0,5),(39812,0,6),(39544,0,7),(40064,0,8),(39925,0,9),(39680,0,10),(40182,0,11),(40319,0,12),(19815,1,1),(40038,1,2),(39721,1,3),(38795,1,4),(40589,1,5),(39087,1,6),(40529,1,7),(38699,1,8),(39864,1,9),(40293,1,10),(39131,1,11),(39926,1,12),(41774,1,29),(20318,2,2),(39655,2,3),(38502,2,4),(40165,2,5),(39773,2,6),(40601,2,7),(38996,2,8),(40012,2,9),(40031,2,10),(39633,2,11),(39872,2,12),(19807,3,3),(39501,3,4),(40042,3,5),(40136,3,6),(40246,3,7),(39844,3,8),(39855,3,9),(39994,3,10),(0x358fd0,3,11),(39368,3,12),(0xdaf21,3,13),(0x327a7,3,29),(0x268ab2,3,35),(38012,3,43),(0x2ef4fd,3,47),(0xc36a4,3,52),(0x22c556,3,53),(0x8a41b,3,56),(20114,4,4),(40353,4,5),(41156,4,6),(40142,4,7),(41110,4,8),(39577,4,9),(39732,4,10),(39396,4,11),(38232,4,12),(19879,5,5),(39007,5,6),(38708,5,7),(39525,5,8),(39746,5,9),(39412,5,10),(40013,5,11),(40933,5,12),(20184,6,6),(38627,6,7),(40524,6,8),(39705,6,9),(38854,6,10),(40555,6,11),(39855,6,12),(19783,7,7),(39133,7,8),(0x2773de,7,9),(40194,7,10),(40534,7,11),(41150,7,12),(0x1ada3,7,27),(0x30cc64,7,44),(20352,8,8),(39558,8,9),(39326,8,10),(40014,8,11),(39074,8,12),(19959,9,9),(39938,9,10),(39822,9,11),(39917,9,12),(0x2e9b5,9,25),(0xaf3b3,9,55),(20260,10,10),(39910,10,11),(40445,10,12),(19802,11,11),(38907,11,12),(0x2a27e0,11,44),(0x10802a,11,47),(0x1890b4,11,49),(0x87902,11,54),(19643,12,12),(92044,13,24),(0x1961c,13,44),(0x28f5f,13,47),(1593,16,43),(0xc5aad,16,47),(0x3037f,16,56),(39693,17,34),(0x1d392,18,46),(0x7d90c,18,49),(77346,18,52),(3432,20,43),(0x33d57,20,53),(48226,20,57),(0x19fac,24,24),(16365,24,29),(0x66f9b,24,34),(10142,24,40),(5751,24,43),(0x80b84,24,47),(0x3b8ba,24,49),(0x422b0,24,51),(0x2e2af,24,52),(0x236e5,24,55),(0x23e5a,29,29),(905,29,43),(0x18ecd,29,44),(0xc7655,29,47),(0x3c59a,29,49),(41886,29,56),(0x4882e,31,35),(22865,31,47),(0xbe3d1,34,48),(0x3af32,34,52),(87033,34,56),(0x1b95f8,35,36),(0x46cff,35,54),(0x12840c,36,53),(0x9c1cf,36,56),(38486,43,55),(0x1e7d0,44,44),(0x5bc5f,44,49),(6632,44,53),(0x3e73e,44,57),(0x186fdd,47,47),(12343,47,53),(0x2380e5,47,54),(0x867a3,47,56),(0x302c8,49,55),(31172,50,50),(44888,51,54),(0xeece1,53,54),(0x390a2,54,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(589,![13,1,34,-3,-21,12,27,-22,-9,1,-40,6,1]),(429,![18,-21,-16,-15,-33,33,24,38,0,-1,11,-27,-40]),(793,![38,-40,-1,9,10,-1,-22,-8,-22,-4,-2,-2,6]),(686,![3,-15,20,4,-7,-40,15,26,2,8,9,25,-9]),(969,![2,28,27,1,-40,8,-32,22,-37,8,21,-7,26])]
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
theorem conclusion : AffineWireTree.Solves t1108 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1108

namespace W113Vega13.C08.N1111
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1111
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1111.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0xce3909f2cc067e369d77a,0x1001200111000,[.raw 2 0x1f7f57f 23 0x13a021931192c012b012a32240a200a1f0a1e141b6413]⟩,⟨2,0x5e207290ac6c608c508fc,0x2001100111000,[.raw 2 0x3f5f57f 19 0x13a0214370f2c012b081e0210120e1e0b280f]⟩,⟨2,0xc6e850dd82e43673751c2,0x1001010121100,[.raw 2 0x1f7775f 21 0x1330214370f2c012b081e101d0210020e1e0b2811]⟩,⟨2,0x3dc0797453bb678c9e9b4,0x110110201100,[.raw 2 0x35d7f5f 10 0x12f020704012e020104]⟩,⟨2,0x2106cbef27e8ce329f4cc,0x1001001210001,[.raw 2 0x1f7ddfd 8 0x12e020127020b04]⟩,⟨2,0x3204acac328b2aa5caa2c,0x1101001210001,[.raw 2 0x177ddfd 8 0x12e020b04012702]⟩,⟨2,0x2e2eae8453bcde86991a6,0x1001100211000,[.raw 2 0x1f5fd7f 29 0x13a02492b242a02290dd623142005e41e141a0a160a1202fc0e0ea115]⟩,⟨2,0x4995b07a609ae05d0aefe,0x110100201100,[.raw 2 0x35dff5f 23 0x12f0201290521051e0a1a2019051705150511050d6913]⟩,⟨2,0x50e780967136079d95592,0x10110201110,[.raw 2 0x3dd7f57 8 0x12702012e020b04]⟩,⟨2,0x3af8390e94776b9c3a0b4,0x20101111000,[.raw 2 0x3fdd57f 16 0x1350134012f020708012c020b020906]⟩,⟨2,0xd37e60304eeee3c0db96,0x120101111000,[.raw 2 0x37dd57f 37 0x1c83901af37193502de2f072b012901281420461e501d0a103c0d320b03a91b012c020904]⟩,⟨2,0x5e91ecdfca8226ff6df1c,0x1001011210011,[.raw 2 0x1f75df5 23 0x1290521051e0a1a2019051705150511050d6913012f02]⟩,⟨2,0x3b3b54ecfba65ec6f7c2c,0x1001211010011,[.raw 2 0x1f75df5 21 0x53a05340531052c041f021d021902180a11012f02]⟩,⟨2,0x19830128bff51ba46cd0,0x1101011020011,[.raw 2 0x1775ff5 11 0x131021932012b01261907]⟩,⟨2,0x6ce0ea89202a5172e02c,0x210100101100,[.raw 2 0x3ddf75f 6 0x12f02013102]⟩,⟨2,0x172a11f7154cea0002800,0x120110101100,[.raw 2 0x37d775f 31 0x12f020704193a1e3519341932052e052c012b021d02140211140e0c0d3c19]⟩,⟨2,0x266027c38fc91575bff68,0x2010011000111,[.raw 2 0x3df5fd5 10 0x12c020604013a020b04]⟩,⟨2,0xa68d3a227dfd290114a6,0x110211000111,[.raw 2 0x35f5fd5 23 0x1931192c012b012a32240a200a1f0a1e141b6413013a02]⟩,⟨2,0x4a2efa515514b225a1f80,0x2110011000111,[.raw 2 0x35f5fd5 19 0x14370f2c012b081e0210120e1e0b280f013a02]⟩,⟨2,0xa4a3efcf9925d4ee8fcc0,0x110101020011,[.raw 2 0x35ddff5 21 0x14370f2c012b081e101d0210020e1e0b2811013302]⟩,⟨2,0x6b650c80ae9f42e11f20,0x1020110100100,[.raw 2 0x1fd77df 16 0x134012f012c0207080135020b020906]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1111.length) := [(0x1755ee68fac2d4e2c861c4,3,15),(0x1d3f56436fd3ac0d62cd50,3,16),(0x3673e360e44dd71c1ab94,3,43),(0xce5697c0977d70db0dc6c,13,14),(0x905c24445afa26df524bc,13,31),(0xf05bf92d03a07e35f422,14,43),(0x123196bb5b313cc6c8dc1c,14,49),(0xd27603ab6561a33bb61f0,15,47),(0xb88608f571a23452f983a,16,49),(0x3bca79d2153b122173570,17,17),(0x179b77c98c1fe4e3adec48,17,35),(0x69b264c0919cdfa6a9c4,17,43),(0x13dc369c2ea854fd991f06,17,55),(0x3bcf392abfbc27e08578,17,57),(0x1610af0529ae8acacf0e6,18,43),(0x1d4ff6efc93f116306060a,18,49),(0x3419180bda41463905a4e,18,55),(0x7f783973c69262fbe1864,19,49),(0x125fd0545ce886215d3094,20,44),(0x877488d8423e28a47fca6,21,57),(0x7a98034118afd0fccb25e,22,44),(0x13c093865751bf2f4e0b3a,22,49),(0xa305224b19911ae981064,23,57),(0x2181fb31bb4bfadd74694,24,24),(0x51fb417dce2176bbabeb8,24,44),(0x1b76c4dfb4128d64a8ca0c,24,51),(0x12b2b8e8efc9cbe2516dd6,24,56),(0xe017a1ccc84f27f12ea08,25,25),(0x2c10e243f9c1413a8ae0,25,26),(0x1524137fd41e44642b2ac0,25,27),(0x2711d9e67b78e52a21a9ec,26,35),(0x19b6bb29dedff54864bc82,26,44),(0x1eafbe517cd5d36d583f88,26,55),(0x3d304a90554c42ed709d0,27,30),(0x450412e94405342f88f6c,27,32),(0x493fb6b631db81bd6ae4,27,43),(0x8c6d62855cc8bf2511fbc,27,52),(0xb51c1376827213923d9be,27,57),(0x854101274da599826ba00,29,29),(0xaa5da672cfa36f659d08,29,42),(0x12b92eefa0b8c3adfb3560,29,44),(0xfbf27ffc5070be5652102,29,52),(0x8c23db9585ff0620b7e18,30,31),(0x19effab5f3bf6ee8bc9b6,30,53),(0xeffaec4bd35e25652884,31,32),(0x27a13428d2889cddfc5738,31,35),(0xd8527b726df91157be26,31,43),(0x129d36a81386bd3ff51f2a,31,44),(0x167af116491687daa9e4d0,31,47),(0x11c4d98e66c0f4d6d6be3e,31,53),(0x11e294b71aa5b180281b12,33,47),(0x13dffd5c2e99b3cea1775e,33,53),(0x85685cd77d20ceb08fc,38,43),(0x36dc9bce09abd9ae66089,38,47),(0x121f4bfddee3a292513f2,38,51),(0x1456466e2e17f186b77cd,40,44),(0x551a1d6c2927c1823bd93,41,47),(0x513187cc3ff5c6a2d2bf2,41,53),(0x4e71002daa475940be5fa,41,58),(0x32848985aca689354302b,42,47),(0x13548b1c9059b0281fb4,42,51),(0x1de9ee6da1edd00f5f16d,42,57),(0x26f79d76700245a61f46,42,58),(0x1128d14f5aa440ccc8f6,43,43),(0x228f93bb9aa4e32dee1a5,43,47),(0x1258228f7608be504b411,43,49),(0xc431cac1cd233568616a,43,51),(0x30ab594ddc2565f45f98b,43,57),(0x18fd325f3e9693c87e067,48,58),(0x445711b0a62d80d7e9f9f6,53,55),(0x1dd54e96186e60aafae7c7,55,58)]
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
theorem conclusion : AffineWireTree.Solves t1111 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1111

namespace W113Vega13.C08.N1112
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1112
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1112.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0x746c2257c8057c46f56c8,0x1000100111200,[.raw 2 0x1fdf57f 8 0x13002013a020904]⟩,⟨2,0x87f0c63218e60d4571cd8,0x110101020011,[.raw 2 0x35ddff5 22 0x1963a019637062b01290a21781d3c1002c50f013302]⟩,⟨2,0x15eca8e2abcd99178e988,0x1001102111000,[.raw 2 0x1f5f57f 6 0x12d02013a02]⟩,⟨2,0x3462d7167da6fbd1d408c,0x1001100111200,[.raw 2 0x1f5f57f 8 0x130020904013a02]⟩,⟨2,0x11dabbd590f32a05f1f64,0x110110201100,[.raw 2 0x35d7f5f 10 0x12f020704012e020104]⟩,⟨2,0x2b8603097c51877b151b0,0x1001010121100,[.raw 2 0x1f7775f 22 0x1330201963a019637062b01290a21781d3c1002c50f]⟩,⟨2,0x2efe413379e9b61452bb4,0x10110201110,[.raw 2 0x3dd7f57 8 0x12702012e020b04]⟩,⟨2,0xf701862e64a3ffbed9b6,0x1001001210001,[.raw 2 0x1f7ddfd 8 0x12e020127020b04]⟩,⟨2,0xb28f923d5b6a7192edd6,0x1101001210001,[.raw 2 0x177ddfd 8 0x12e020b04012702]⟩,⟨2,0x1074ce1574c121d2d545c,0x2010010000111,[.raw 2 0x3df7fd5 8 0x12c02012d020b04]⟩,⟨2,0xe8763f006de83d7b05c0,0x2110010000111,[.raw 2 0x35f7fd5 8 0x12c020b04012d02]⟩,⟨2,0x2818351308caba70bc0f8,0x1020010000111,[.raw 2 0x1ff7fd5 35 0x12c0203b8391935193202d42f082632231e1e01ec1d5a1c1e1a0a161e11321005b21b]⟩,⟨2,0x312ab609beb3299e30610,0x120110101100,[.raw 2 0x37d775f 16 0x12f02070401350134012c020b02090a]⟩,⟨2,0x1d92d70730e563400a8f0,0x1020110100100,[.raw 2 0x1fd77df 16 0x134012f012c0207080135020b020906]⟩,⟨2,0x153dee8bc3111c55a119a,0x110012000111,[.raw 2 0x35f7fd5 6 0x13a02012d02]⟩,⟨2,0x2085fdc03c87a1eff6036,0x1101011020011,[.raw 2 0x1775ff5 11 0x131021932012b01261907]⟩,⟨2,0x1cc86a459f5c9d1d12872,0x1001102110000,[.raw 2 0x1f5f5ff 8 0x13402013a020304]⟩,⟨2,0xfeae234e4f4e6a8b4a30,0x1021001010011,[.raw 2 0x1f7ddf5 16 0x1350134012c020b02090a012f020704]⟩,⟨2,0x1261f08d11887527da8e,0x110101200100,[.raw 2 0x35ddfdf 16 0x13a0134012f06013801350133020108]⟩,⟨2,0x507c30e55f529a102bea,0x110101200110,[.raw 2 0x35ddfd7 16 0x13a0134012f02010801380135013306]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1112.length) := [(0xb6542ffaf6af0a6052904,3,13),(0x6b134263a600df9d2f9c,3,38),(0x2d707eeb1e73ff0e0bc32,3,43),(0x338ad6cf88fd20883046,13,43),(0x10f37385470a8c70f4d116,13,44),(0x635ee3dfc7e02aea5b638,13,49),(0xd2813e67fd1b72c48120,14,25),(0x2585f4bde4ec6e301483e,14,58),(0xe6d1fb10d4913aa705e8,16,16),(0x10a2918b0b949f78056e,16,43),(0x340689b2906082c926b3e,16,49),(0x5a3cce800e2a765c59466,16,53),(0x8ee7bd296046ca78c10ba,17,48),(0xc014bcaae4068814a280a,17,49),(0x327aa7f3bc75af70e355e,17,51),(0x1a9f59bdee01dd951743f8,18,35),(0x46144ae48e398e63ebcd8,18,47),(0x808160e1145ffca885d06,18,49),(0xdb0e8206f7499f8833a0,19,47),(0x32b4b6a2812d34c876872,19,57),(0x525c86b0148ffff3a122,20,53),(0x2f504428dc37f6454ff4c,22,44),(0xb19d61a245bda13127df2,23,57),(0xc7a61a07c13daf1a5edb4,24,35),(0x33564a86b98cef856eaa,24,38),(0x1315787942f36e837a7f2,24,43),(0x831f475562ead15921fe,24,46),(0x1ce951c1d5eacc62d12d34,24,47),(0x5b6005c982bc15271ba52,24,52),(0x11112d34bad5417d62578c,24,57),(0x2e43e2923f1a50805cd94,25,25),(0x4b02c291aab28f3aec914,26,44),(0x1887def008f2162d5d928,26,49),(0xa9fb00dbb7672bd0ff2c,26,57),(0x5c7b1143e75054ec4c8c4,27,27),(0x1e712b622aa44e7f8a8e,27,50),(0x3530555a45bff95a3fffc,27,56),(0x16e7dc8ecc4af38a767236,27,57),(0x8a92f84c98b6b712f59e4,29,29),(0x16fcef08d361ca42b53c,29,40),(0x317a2f295bb695be4e72,29,43),(0xb345452e3d678b66822aa,29,47),(0xdf71f70ad54f91e27980,29,53),(0x1095caaa0c0d7bab45d3e0,29,55),(0x140f10ff9084254c1ec58,29,56),(0x9b4ee66425b5039c7ceca,30,50),(0x11076ce41e4d0c389dbafc,31,35),(0x10a93f7f7d10b7320266a2,31,47),(0x6513aefd9f51328b1e022,31,53),(0x40f7e735efc9ddcadaa90,31,57),(0x413a0b399d617f3751e30,31,58),(0x6778072d092fd1bf95fdc,32,55),(0xebe2157c1c3dfcdc7a736,33,47),(0xc46a1947f1321b69f6fbc,33,53),(0x26503db9cc21435022a972,35,56),(0xd1cf495fcf689186c2bb,38,47),(0x957e7a12a370b9831bca,38,50),(0x3d4123d348fcb8cc16ea,38,55),(0x1115e20e5aada3a80c826,38,56),(0xd992c744d02300288fc7,40,53),(0x10f0a0cbc2cbada0ccfed,41,47),(0x18bbe21ebf537d10853c5,41,50),(0xac63804f3a8ac9f5a3c5,41,53),(0x16813a2d736ce683a802c,42,47),(0x4d13ea27fa54efeac223,42,50),(0x3527e007e24ddc6081ef,43,45),(0x928df471ffa9d41455d7,43,47),(0x171234963626e8e41085b,43,55),(0x16c5c5deebdabd6f513cd,43,56),(0x18ca89adffaa9d6da5f3,43,57),(0x9fb9a295cb2fa1b8d4d05,48,51),(0x1a48822e87baa9dad47842,51,55)]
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
theorem conclusion : AffineWireTree.Solves t1112 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1112

namespace W113Vega13.C08.N1114
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1114
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1114.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0xac8a6728449b5b96a49dc,0x1000100111200,[.raw 2 0x1fdf57f 8 0x13002013a020904]⟩,⟨2,0x1d92c5017aa984bd66cc4,0x1001100111200,[.raw 2 0x1f5f57f 10 0x1390133012d06013a02]⟩,⟨2,0x2ed5439ba46b2b2a98272,0x1001102111000,[.raw 2 0x1f5f57f 6 0x12d02013a02]⟩,⟨2,0x2f9bdf16e78b1beb01258,0x110110201100,[.raw 2 0x35d7f5f 10 0x12f020704012e020104]⟩,⟨2,0x3bf605861e0d30d217688,0x10110201110,[.raw 2 0x3dd7f57 8 0x12702012e020b04]⟩,⟨2,0x1206775007e876166282,0x1001100111002,[.raw 2 0x1f5f57f 14 0x139013801350133012d0a013a02]⟩,⟨2,0x60c7825f46f844ddcee80,0x110101020011,[.raw 2 0x35ddff5 22 0x1963a019637062b01290a21781d3c1002c50f013302]⟩,⟨2,0x1ee238e979a38707bbee4,0x1101011020011,[.raw 2 0x1775ff5 11 0x131021932012b01261907]⟩,⟨2,0x135c51f67263e4ff8d1e0,0x110101000112,[.raw 2 0x35ddfd7 27 0x53a143905350a34052e041f021e0211020e191301380135013306]⟩,⟨2,0x17ad5db0dea91b0015880,0x1021011010011,[.raw 2 0x1f75df5 35 0x1b935373401822c032608211e1d161b1e1934181e171e151e1401860d03d11b012f02]⟩,⟨2,0x6cfa6beb171bd2c4c9c6,0x120110101100,[.raw 2 0x37d775f 16 0x12f02070401350134012c020b02090a]⟩,⟨2,0xeb8f01217bac4cc2cc5e,0x1001010121100,[.raw 2 0x1f7775f 22 0x1330201963a019637062b01290a21781d3c1002c50f]⟩,⟨2,0x61eca499376e3983712c,0x2010010000111,[.raw 2 0x3df7fd5 8 0x12c02012d020b04]⟩,⟨2,0x10187cd9783b2ca84557c,0x110110001112,[.raw 2 0x35d7f57 10 0x1390207020306012e02]⟩,⟨2,0x1f4d87715416e6c0cc124,0x110012000111,[.raw 2 0x35f7fd5 6 0x13a02012d02]⟩,⟨2,0x2fba7787650750a176bd2,0x1020110100100,[.raw 2 0x1fd77df 16 0x134012f012c0207080135020b020906]⟩,⟨2,0x359c5555cfb2223bc984,0x121101111000,[.raw 2 0x375d57f 16 0x1350134012f020b020902070c012c02]⟩,⟨2,0x6ea12787496ad6a3dae2,0x1101001210001,[.raw 2 0x177ddfd 8 0x12e020b04012702]⟩,⟨2,0x2a7aacec8fae41f9c1d4c,0x110001021011,[.raw 2 0x35fdf75 21 0x135020b04053a05390534052f02190618020d0a0f]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1114.length) := [(0x102e046be9e4f8a327d06c,3,13),(0x4adec9419f063bcbae7d2,3,38),(0x4bfc98c2bdcb4e3ce15c,3,40),(0x302fd06c968635fdc3130,3,43),(0xd0d91fe79f9e2425112e,9,40),(0xd0eaa4f3d9487d544ba3a,13,44),(0x12c1edca8185ede2e6b5e,13,49),(0xc8fe91df7870296ccd1ce,13,53),(0x5a1f7a5d96927e34820b4,14,58),(0x2e7c0ecd8d3b3a382c670,15,47),(0x4d842b826784bc48fc4c,16,16),(0x4895753b363fc9d4ea414,16,44),(0xee022b97b705210ffbee6,16,47),(0xa2f462ee34c7df12a5a6a,16,49),(0x114ff47369c08d131e22ea,16,53),(0x50c3207bc3b56215b95c8,17,48),(0xa979dd727fcc4cb96cda2,17,49),(0x168d80352bf9f3c936948,17,52),(0x1cffd22166208e071e60c8,18,35),(0x17cc3a7c220d22917f4ea,18,51),(0xb0c408dd388b7bd21d7f0,20,35),(0x98a90437105ef6f7459d6,20,53),(0x1055aa1fd1486f7c7adfc,20,58),(0xa5ac969d8e13e095304c8,24,35),(0x6035faaa97d540d29bde,24,38),(0x5a9684cdcc3b4107d25e,24,40),(0x85af33c060b75c67b61c,24,43),(0xd640f6b2e9902902072ea,24,47),(0x31e5439c0e12b2dd6159c,25,25),(0x127866907b7976ccfde62,25,45),(0x4b3a31e0deab0e1ee6e26,25,55),(0x34855de41d3b2cc23a424,26,49),(0x77e15497af4e4be9dacc8,27,27),(0x11425ed955c28a84e5a58,27,30),(0x5d19076ee419f5f09b854,29,29),(0x3b9b6062f97d297e4e62,29,43),(0xd02ca759e9b8deef279d8,29,47),(0x69dd3907d9cb59de6d6cc,29,53),(0x18d5d1239211ffc5a9c828,29,55),(0x483e5492640c84f39fe60,30,44),(0x69d8effc54f37e4f0e8e0,30,50),(0x5b1a2a7b860a22acffa30,30,52),(0x17be266b4dc5ca38a27c68,31,35),(0xc4916c9fa101ebe8a8a6e,31,47),(0x10090c4dfff2414140eb8c,31,53),(0xe320dbbc1accdc24212f8,32,55),(0x18b594a69192adbcfda6aa,33,47),(0xe6ca8761e2cc9ba8b066,35,42),(0x18807b7c19d9f8479e18ee,35,44),(0x175f4fa48d3dcc6ff456ac,35,56),(0xfa0b8bcd559483f1d9bfc,35,57),(0x6380ff1d8db31c757de5,38,47),(0xf5fed0457ada773f19d9,38,56),(0x253a7fe6966f127f66aa,40,47),(0x7f4627a0b4811e7c100a,40,53),(0x33c6a82223f4d48461ae,40,56),(0x16fe8c5f18c1b23c20b1f,41,47),(0x1ea62577e639d8c1cd75,41,53),(0x739f4e58a8b0c98bb311,42,47),(0xb49129c726c99b90629,43,43),(0x17462e4c69027d45eb45,43,45),(0x7af1ba9cded986f10227,43,49),(0x1c6e2de29acba4586778e,43,55),(0xc5b2216ef8ebabbf043,43,56),(0x79d96f48e90982d96423a,44,51),(0xf257fca91f17ac6a16c5e,47,54),(0x590ba11a3a93a3cd5941b,48,48),(0x187e86a5c94b362d51d87c,48,51),(0xd026bf42c434ac21f53f6,49,49),(0x1f787917d7af735645325f,51,55),(0xb733b1cd2cf94c30e8276,51,56),(0x650be6e4d0525e7adb64f,53,54),(0x60c0df6a4172f3f826942,56,58)]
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
theorem conclusion : AffineWireTree.Solves t1114 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1114

namespace W113Vega13.C08.N1115
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1115
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1115.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x60d7cf061ba1a6ca961496,0x1001010111200,[.raw 2 0x1f7757f 8 0x133020139020604]⟩,⟨2,0x720ebe82ef0f71c9bd2c42,0x1001011210011,[.raw 2 0x1f75df5 23 0x1290521051e0a1a2019051705150511050d6913012f02]⟩,⟨2,0x3ca1c414a041523fbd2b24,0x1001200111000,[.raw 2 0x1f7f57f 23 0x13a021931192c012b012a32240a200a1f0a1e141b6413]⟩,⟨2,0xa91d6d72fc462345f37fda,0x2001100111000,[.raw 2 0x3f5f57f 19 0x13a0214370f2c012b081e0210120e1e0b280f]⟩,⟨2,0x33bad145548c69f5b09dda,0x1001001210001,[.raw 2 0x1f7ddfd 8 0x12e020127020b04]⟩,⟨2,0x20aa44e14f778bf5bdc71e,0x1001010121100,[.raw 2 0x1f7775f 24 0x13302019639019637062b01290a213c1e3c1d3c0d02c511]⟩,⟨2,0x3157a3e18a4a48640fc4ec,0x1101001210001,[.raw 2 0x177ddfd 8 0x12e020b04012702]⟩,⟨2,0xef575382d72934993a070,0x110110201100,[.raw 2 0x35d7f5f 27 0x12f0207040a3a0a390a350532052e0a230a1902130411040e1e15]⟩,⟨2,0xb19ad63de6c850279c504,0x1001100120100,[.raw 2 0x1f5f7df 14 0x13901340133060135020b020706]⟩,⟨2,0x24d9c9f860734e99d97ac0,0x1021011010011,[.raw 2 0x1f75df5 35 0x1b935373401822c032608211e1d161b1e1934181e171e151e1401860d03d11b012f02]⟩,⟨2,0xa894787272c5dd63d818e,0x110101000112,[.raw 2 0x35ddfd7 12 0x13902060401380135013306]⟩,⟨2,0x17cd6a152f8b8f716de8de,0x10110201110,[.raw 2 0x3dd7f57 8 0x12702012e020b04]⟩,⟨2,0x5ca16b68c11d97ea977538,0x120100101100,[.raw 2 0x37df75f 35 0x12f0201b935373401822c032608211e1d161b1e1934181e171e151e1401860d03d11b]⟩,⟨2,0x10536c51b544c1338a47b4,0x120101111000,[.raw 2 0x37dd57f 16 0x1350134012f020b02070a012c020904]⟩,⟨2,0x1c8a0e5baa1ce5a2ccd99a,0x20101111000,[.raw 2 0x3fdd57f 16 0x1350134012f020708012c020b020906]⟩,⟨2,0x5837f77efaa4c611040646,0x110101020011,[.raw 2 0x35ddff5 24 0x19639019637062b01290a213c1e3c1d3c0d02c511013302]⟩,⟨2,0x2ae8d6dbf03343351ac50e,0x2110011000111,[.raw 2 0x35f5fd5 19 0x14370f2c012b081e0210120e1e0b280f013a02]⟩,⟨2,0x2944f14774074695ce3a30,0x110110001112,[.raw 2 0x35d7f57 10 0x1390207020306012e02]⟩,⟨2,0xa2a558b78af5f9967300a,0x1020110100100,[.raw 2 0x1fd77df 16 0x134012f012c0207080135020b020906]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1115.length) := [(0x2528ceef8d84343b09e2748,3,15),(0x70d081c70e0efcaa856bfc,3,16),(0x27cd29b9951a58dd492876,3,43),(0x1094c33b56dec55ec96b384,3,44),(0xfb8ecbfffa25422d4d874,7,40),(0x367a334608483bfbd1ceb5c,9,25),(0x220759464e9741fe1dc2c2,9,38),(0xec40a6ad11679d07e3c80,9,43),(0x118bb38d132893ccc488674,13,14),(0x5a9a3596ffe2266e9042b8,13,53),(0x6ba5704470024c62367374,13,57),(0x57a61fe6c37d82011ec08,14,29),(0xb775cd6de3ef61994437c,14,43),(0xa9e7623d8665aac733063c,14,49),(0xeaf11ab93304a1e959e32c,15,47),(0xadcfa5ad5474a73a9e950,15,51),(0x126791e45cf7ac90dc6321e,15,58),(0x32d3abb95b6cddff03f032,16,44),(0x8addda8293577b28d52434,16,49),(0x6bb20a72f7d1ce037c4ba2,16,57),(0x5854c655d7a0512ee2f534,16,58),(0x62822dbd574cbc27f12a00,17,17),(0x19abc9db1905878de18dad4,17,35),(0x17bfc762bf58516ae2e152,17,43),(0x3fb3486ee20f2477118,18,43),(0x1506ec7cea1068350b64e38,18,49),(0x9b916aa583c89d21063df6,18,53),(0x6376216c017037ee7c7d3e,18,55),(0x15960ad05697357c32bf2e,21,53),(0x3faf088d993b082b01a86a,22,44),(0x92ae9d0ec622c30f4afbe8,22,49),(0x34a2146299943ab0c874fc,22,51),(0x2d2177f57ee2ceb3737eaa,24,47),(0x238dfb6db89867f99bc388,24,56),(0x1b31a18a9cd15a795addac6,24,58),(0x5f4676d8566dc9f7b99464,25,25),(0x23757334021d1d529481e8,25,27),(0xb18078413ba83feb622af0,25,46),(0x34358edada176262cc0afe,25,58),(0xc46d0fb15175d311540288,26,35),(0x12d26b4dc68d8676122d306,26,44),(0x50ee53f9b59e3c9459487a,26,49),(0x6aa6bde7124e5513979ad0,26,55),(0x75e312f2a597ca235b39b4,27,35),(0x2b62944368064817d08ee,27,38),(0xa883b93e4def71aed44ca8,27,52),(0x12946777c6c21a1d84f13a4,29,52),(0x3da887dff64273c39d5810,30,31),(0x1c3459cfd42022cdda9e0a,30,46),(0xc72ff6744be1fd0ac56c40,31,35),(0x72dcd1bfd80353b6734652,31,44),(0x2584f84b31775bd1069fa0,31,47),(0x30edc94aca138c4ece8cdc,33,47),(0x3d5fa7dee6a18aad2d44aa,33,49),(0x133520be6c7b549ba563a70,33,53),(0x91a2448c7c879cbf4e349,38,47),(0x1d05851bd7e83023e37cb9,38,51),(0xb4984b07d8926dea63d81,38,57),(0x1b94bec219a6ff9e931bb,40,43),(0x284f97057f14d837fdcf2,40,44),(0x870bf98a7dbd24098f14,40,53),(0x217ad060a731b919b75a9d,41,47),(0x1fc6f1b6e729aeb1efe8f4,41,53),(0x271fa9daa966176bd462e3,41,58),(0x227a03a8c9be6ba4143a7b,42,47),(0x10090f461d6ffe2fa149cd,42,51),(0x2b0486578c55fab34123d,42,53),(0xceff30d23a54825437ee,43,43),(0x596acb45a5901cc3f1f91,43,49),(0x4e78472be529d41fbc741,43,51),(0x1e8aec214e6a1e0e17c96,43,54),(0x17508a46eac66dfaba45da0,44,58),(0x1358b3323104f80513e1617,53,55)]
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
theorem conclusion : AffineWireTree.Solves t1115 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1115

namespace W113Vega13.C08.N1117
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1117
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1117.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,15438,0x120110101100,[.raw 2 0x37d775f 32 0x12f02070432371936693569343730192c012b201d02161414340e200d01d219]⟩,⟨2,63745,0x2001101111000,[.raw 2 0x3f5d57f 10 0x12d020131012f012c06]⟩,⟨2,0x2fbc0,0x2110010000111,[.raw 2 0x35f7fd5 10 0x131012f012c06012d02]⟩,⟨2,0x255d7,0x1021001010011,[.raw 2 0x1f7ddf5 32 0x32371936693569343730192c012b201d02161414340e200d01d219012f020704]⟩,⟨2,94454,0x110110201110,[.raw 2 0x35d7f57 10 0x131012f012706012e02]⟩,⟨2,0x1bb9e,0x1001110120100,[.raw 2 0x1f577df 43 0x1963602ac3402c53102c52f01af2c072b012901260a1e461b0a1901961801c80702de1b01350131012f06]⟩,⟨2,10953,0x1101011020011,[.raw 2 0x1775ff5 11 0x131021932012b01261907]⟩,⟨2,14518,0x2101011010011,[.raw 2 0x3775df5 10 0x13102012f012d012c06]⟩,⟨2,42370,0x110111000112,[.raw 2 0x35d5fd7 23 0x1931192c012b012a32240a200a1f0a1e141b6413013702]⟩,⟨2,0x19091,0x1001010121100,[.raw 2 0x1f7775f 26 0x13302193619353231192f012b012a0196240a201e1d0a0d7d15]⟩,⟨2,73399,0x1101011010021,[.raw 2 0x1775dfd 6 0x13102013202]⟩,⟨2,33647,0x10110201110,[.raw 2 0x3dd7f57 10 0x127020131012f012e06]⟩,⟨2,75667,0x1001000111002,[.raw 2 0x1f7f57f 23 0x137021931192c012b012a32240a200a1f0a1e141b6413]⟩,⟨2,11132,0x110101020011,[.raw 2 0x35ddff5 26 0x193619353231192f012b012a0196240a201e1d0a0d7d15013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1117.length) := [(4253,0,0),(9276,0,1),(9181,0,2),(8750,0,3),(8911,0,4),(8778,0,5),(8965,0,6),(8507,0,7),(9386,0,8),(8659,0,9),(8399,0,10),(8872,0,11),(9382,0,12),(5244,1,1),(8701,1,2),(8982,1,3),(8572,1,4),(8489,1,5),(8491,1,6),(7575,1,7),(10540,1,8),(8066,1,9),(8115,1,10),(8958,1,11),(9907,1,12),(4416,2,2),(8560,2,3),(8240,2,4),(8825,2,5),(8502,2,6),(9786,2,7),(8725,2,8),(8781,2,9),(9434,2,10),(8669,2,11),(8843,2,12),(4270,3,3),(8770,3,4),(9795,3,5),(8691,3,6),(8726,3,7),(8881,3,8),(9169,3,9),(8137,3,10),(8476,3,11),(8997,3,12),(99950,3,43),(0x2c9ce,3,44),(0x77b6a,3,47),(0xf8216,3,54),(4603,4,4),(9560,4,5),(8872,4,6),(8399,4,7),(8541,4,8),(9334,4,9),(8589,4,10),(8728,4,11),(8415,4,12),(4137,5,5),(9129,5,6),(8427,5,7),(8399,5,8),(8790,5,9),(9096,5,10),(8971,5,11),(8874,5,12),(4573,6,6),(8858,6,7),(8511,6,8),(9260,6,9),(9180,6,10),(9091,6,11),(7877,6,12),(5601,7,7),(7566,7,8),(9020,7,9),(9908,7,10),(8447,7,11),(8929,7,12),(0x619ba,7,14),(0x15dabb,7,24),(0x15eb2d,7,44),(0xd2899,7,54),(5281,8,8),(8084,8,9),(8153,8,10),(8976,8,11),(9794,8,12),(4619,9,9),(9257,9,10),(9008,9,11),(8267,9,12),(4600,10,10),(8897,10,11),(8220,10,12),(4254,11,11),(8843,11,12),(0x3b4a01,11,44),(0x743eb8,11,47),(0x5b3c9,11,49),(0x2124d5,11,54),(4918,12,12),(35027,13,29),(0xaf8f3,13,44),(32963,13,49),(0x53a2b,14,24),(0x6fb76,14,36),(16862,14,43),(0x24e7e,14,47),(0x1baa72,14,49),(0xa5a59,14,54),(65143,16,31),(0x31ff4,16,49),(0x28391,16,54),(0x1ab7f,17,47),(49745,17,52),(0x2933f,20,44),(71753,20,49),(0x4b53d,20,54),(26892,22,44),(0x7d9f1,24,44),(0x72e5a,24,46),(86390,24,47),(0x1ce94,24,51),(0x5b4e7,24,52),(0x5105b,27,37),(10235,27,40),(0x34949,27,44),(0x5e8aa,27,52),(0x680de,27,54),(4423,29,29),(0x4f95f,29,44),(0x179d90,29,47),(0x1be0f2,29,49),(0x63d14,29,52),(0x4e884,29,53),(0x2babf,29,55),(0x22b6d,31,36),(0x2699c,31,37),(87919,31,47),(96552,31,52),(0x1d6d2d,36,55),(5548,37,43),(0x8ea86,37,49),(0xfdda8,37,54),(0x45532,37,55),(63354,40,55),(8917,41,55),(0x73d03,44,44),(0x262fe0,44,47),(0xb173c,44,54),(0xee849,44,55),(0x8a517,48,52),(0x4a97f,49,52),(0x5f1ff,49,54),(0x25025d,49,55),(0xef510,52,55),(0x1fe93,54,54),(0x195ec8,54,55),(20494,55,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(89,![17,4,-22,-18,-25,40,-18,23,4,11,-10,0,-19]),(70,![14,40,-13,3,-8,-1,-8,-34,40,-14,-20,0,19]),(2610,![9,15,8,-40,-30,-29,24,1,15,-1,37,-4,-22]),(372,![4,6,23,5,-15,-13,-24,40,6,-19,0,4,26]),(1087,![5,-17,-12,0,-21,22,3,40,-17,15,8,-5,-20]),(604,![40,6,-33,19,-10,-27,-3,-10,6,-6,39,-3,-10]),(2,![4,-6,24,40,10,-19,-30,38,-6,-25,-3,37,9])]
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
theorem conclusion : AffineWireTree.Solves t1117 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1117

namespace W113Vega13.C08.N1118
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1118
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1118.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x25f88,0x1000100121100,[.raw 2 0x1fdf75f 17 0x13002193719361931012b01283209190d]⟩,⟨2,0x22d0c,0x110112001110,[.raw 2 0x35d7f57 8 0x137020304012e02]⟩,⟨2,0x30f34,0x2110010000111,[.raw 2 0x35f7fd5 10 0x131012f012c06012d02]⟩,⟨2,41425,0x110110201110,[.raw 2 0x35d7f57 10 0x131012f012706012e02]⟩,⟨2,10938,0x2110010001111,[.raw 2 0x35f7f55 12 0x131012f012c020308013402]⟩,⟨2,3569,0x110110201100,[.raw 2 0x35d7f5f 23 0x12f020704053605350534052e021a02190413020e1411]⟩,⟨2,47716,0x1001010121100,[.raw 2 0x1f7775f 39 0x1330203db3703f43503c22f192c152b012907e8241e20141f01e61d01d213141001c80d0cc01b]⟩,⟨2,0x1e442,0x1001110120100,[.raw 2 0x1f577df 27 0x1937193619341931192f022b022a28180a0d4b1301350131012f06]⟩,⟨2,19430,0x1101101210001,[.raw 2 0x175ddfd 21 0x32b022a01261925141314120a117d0f0136020704]⟩,⟨2,14467,0x110101020011,[.raw 2 0x35ddff5 39 0x3db3703f43503c22f192c152b012907e8241e20141f01e61d01d213141001c80d0cc01b013302]⟩,⟨2,95919,0x1101001210001,[.raw 2 0x177ddfd 10 0x131012f012e06012702]⟩,⟨2,25178,0x1001001210011,[.raw 2 0x1f7ddf5 23 0x53605350534052e021a02190413020e1411012f020704]⟩,⟨2,0x1cfe4,0x1021001010011,[.raw 2 0x1f7ddf5 29 0x1936053505340530322d192c012b0c1d02160c0e0c0d3c17012f020704]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1118.length) := [(20709,0,0),(41219,0,1),(41321,0,2),(41136,0,3),(41405,0,4),(41168,0,5),(41360,0,6),(40760,0,7),(41285,0,8),(41229,0,9),(41060,0,10),(41299,0,11),(41380,0,12),(20617,1,1),(41179,1,2),(41264,1,3),(41187,1,4),(41312,1,5),(41151,1,6),(41664,1,7),(41187,1,8),(41279,1,9),(41381,1,10),(41124,1,11),(41098,1,12),(20315,2,2),(41397,2,3),(41192,2,4),(41524,2,5),(40879,2,6),(42327,2,7),(41014,2,8),(41368,2,9),(41768,2,10),(40848,2,11),(40680,2,12),(0x1a3fae,3,3),(41371,3,4),(41330,3,5),(41301,3,6),(0x4b2e04,3,7),(41303,3,8),(41121,3,9),(41007,3,10),(41089,3,11),(41443,3,12),(0x2003e,3,24),(63843,3,40),(0xcb756,3,44),(0x2ac034,3,47),(0xf212b,3,49),(20616,4,4),(41117,4,5),(41348,4,6),(41097,4,7),(41336,4,8),(41392,4,9),(41390,4,10),(41635,4,11),(41248,4,12),(20555,5,5),(41341,5,6),(41047,5,7),(41351,5,8),(41286,5,9),(41261,5,10),(41569,5,11),(41396,5,12),(20552,6,6),(41608,6,7),(41162,6,8),(41303,6,9),(41470,6,10),(41145,6,11),(40992,6,12),(20283,7,7),(41489,7,8),(40981,7,9),(40503,7,10),(41423,7,11),(41875,7,12),(0x1c30b0,7,44),(20595,8,8),(41263,8,9),(41390,8,10),(41153,8,11),(41086,8,12),(20559,9,9),(41014,9,10),(41101,9,11),(41394,9,12),(0x158a3d,9,36),(38698,9,40),(0x1e9470,9,44),(0x45b6f8,9,49),(20318,10,10),(41075,10,11),(41769,10,12),(0x8af551,11,11),(41173,11,12),(0xc758d,11,29),(0x579542,11,44),(0x351c23,11,47),(0x326b42,11,54),(20396,12,12),(0x1d3e94,12,49),(0x246eb,13,44),(0x2a506,14,16),(0x39850,14,24),(44634,14,29),(9219,14,34),(0x9224e,14,36),(0x40ff7,14,49),(0x3eaf8,14,54),(11083,16,24),(42569,16,43),(0x4c2f5,16,47),(0x663cd,16,54),(1695,18,43),(0x8eb23,18,49),(0x273d0,18,52),(16809,18,54),(0xb5b71,20,54),(0x350db,24,24),(98861,24,31),(0x96762,24,44),(0x52714,24,45),(0x5408a,24,47),(0x330f6,24,54),(0x3c79f,24,55),(0x61e92,27,37),(5000,27,40),(34225,27,52),(0x2b567,27,54),(38651,27,55),(11379,29,29),(73586,29,31),(983,29,40),(1404,29,43),(0x43b5e,29,49),(0x2de3f,29,53),(82170,29,54),(15579,29,55),(0x697e2,31,47),(56217,31,54),(6186,34,38),(25038,34,40),(0x28d3fa,34,52),(4666,36,43),(0x7773f,36,47),(14550,36,51),(0x519ce,37,49),(0xa9cae,37,54),(49804,40,44),(45863,40,49),(18433,43,52),(0xdb553,44,44),(0x1618c2,44,49),(0x161a06,44,54),(0x8e15d,44,55),(0x3877c,47,55),(0xcc4eb,49,49),(0x1e4303,49,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1061,![10,-10,-39,9,3,10,-16,40,-10,9,29,-10,-28]),(4507,![29,-8,-16,-6,6,-4,-6,-40,-8,2,15,0,-2]),(44,![4,4,12,17,-21,-20,2,2,4,13,23,40,-7])]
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
theorem conclusion : AffineWireTree.Solves t1118 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1118

namespace W113Vega13.C08.N1121
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1121
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1121.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x217f3,0x1000100111200,[.raw 2 0x1fdf57f 8 0x130020135020904]⟩,⟨2,44026,0x110211000011,[.raw 2 0x35f5ff5 10 0x1330207040130020904]⟩,⟨2,4934,0x111211000011,[.raw 2 0x3575ff5 10 0x1330209020706013002]⟩,⟨2,8923,0x1001100111200,[.raw 2 0x1f5f57f 8 0x130020904013502]⟩,⟨2,0x2931b,0x1000200111100,[.raw 2 0x1fff55f 10 0x1300201330209020706]⟩,⟨2,0x26195,0x110011000211,[.raw 2 0x35f5ff5 8 0x135020130020904]⟩,⟨2,8525,0x1001011210011,[.raw 2 0x1f75df5 26 0x12901260a210a1e141a40190a170a150a130a0d01d215012f02]⟩,⟨2,90217,0x1201011010011,[.raw 2 0x1f75df5 6 0x13102012f02]⟩,⟨2,27011,0x110110201110,[.raw 2 0x35d7f57 8 0x127020b04012e02]⟩,⟨2,63872,0x110100201100,[.raw 2 0x35dff5f 26 0x12f02012901260a210a1e141a40190a170a150a130a0d01d215]⟩,⟨2,79118,0x110201000011,[.raw 2 0x35fdff5 24 0x13302012a0229032614210a1f1e1a66180a140a12029813]⟩,⟨2,0x2c2b1,0x210100101100,[.raw 2 0x3ddf75f 6 0x12f02013102]⟩,⟨2,23443,0x1001102111000,[.raw 2 0x1f5f57f 6 0x12d02013502]⟩,⟨2,5197,0x10100121100,[.raw 2 0x3ddf75f 11 0x1932012b01261907013102]⟩,⟨2,1834,0x2010010000111,[.raw 2 0x3df7fd5 8 0x12c02012d020b04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1121.length) := [(11246,0,0),(22069,0,1),(20713,0,2),(20393,0,3),(20296,0,4),(20200,0,5),(19445,0,6),(20966,0,7),(19742,0,8),(19676,0,9),(21015,0,10),(20690,0,11),(19979,0,12),(10471,1,1),(20876,1,2),(20580,1,3),(20569,1,4),(20455,1,5),(20578,1,6),(21205,1,7),(19853,1,8),(20148,1,9),(20946,1,10),(20781,1,11),(20232,1,12),(0x7796e,1,44),(0x23870c,1,51),(10641,2,2),(20746,2,3),(20175,2,4),(20595,2,5),(21418,2,6),(21044,2,7),(20288,2,8),(20896,2,9),(20830,2,10),(21005,2,11),(20753,2,12),(10416,3,3),(20565,3,4),(20808,3,5),(20840,3,6),(20841,3,7),(20820,3,8),(20834,3,9),(20808,3,10),(20831,3,11),(0x234fba,3,12),(0x6dfda,3,13),(28846,3,15),(10200,3,21),(0x732cc,3,22),(0x477be,3,30),(0x196fc5,3,33),(0x2ad396,3,35),(1318,3,40),(0x232b6,3,41),(0x5274f,3,44),(0xd31e0,3,49),(0x13f158,3,51),(10714,4,4),(20579,4,5),(20233,4,6),(20065,4,7),(21592,4,8),(21193,4,9),(20393,4,10),(20284,4,11),(20756,4,12),(10795,5,5),(21893,5,6),(20109,5,7),(20866,5,8),(21017,5,9),(19983,5,10),(20816,5,11),(20595,5,12),(11578,6,6),(19637,6,7),(20591,6,8),(20510,6,9),(19686,6,10),(20649,6,11),(21290,6,12),(11013,7,7),(20594,7,8),(20932,7,9),(21607,7,10),(21148,7,11),(20655,7,12),(29245,7,50),(0xcc70a,7,53),(10932,8,8),(21624,8,9),(20353,8,10),(20470,8,11),(20896,8,12),(10346,9,9),(20408,9,10),(20049,9,11),(21036,9,12),(80573,9,14),(0xe2c31,9,30),(0x183025,9,53),(10959,10,10),(21043,10,11),(21080,10,12),(10312,11,11),(20913,11,12),(0xecf39,11,44),(10671,12,12),(0x3f565,13,24),(1783,13,43),(0x610ea,14,35),(12709,14,49),(55996,14,50),(771,16,47),(0x46c24,17,35),(0x7fac7,17,47),(0x2a945,17,49),(0x77a31,22,53),(0x1f477,24,29),(0x50b70,24,35),(47413,24,39),(0x869ba,24,50),(0x43335,24,51),(0x99290,25,50),(44162,26,35),(0x24ecb,29,45),(0xeaf6f,29,51),(6424,30,44),(0x1ba26,30,47),(28631,31,35),(0x26edf,32,47),(0x37a87,32,51),(35562,35,43),(0x3099d,35,46),(0xe5b18,35,48),(0x32ba34,35,51),(52626,36,47),(21712,37,43),(87558,37,50),(1095,38,43),(941,40,43),(32638,40,50),(194,43,45),(30242,43,51),(75652,44,49),(0x29dc4,44,53),(0xdf816,46,49),(38621,47,47),(0x6b2cc,47,48),(0x1bcc67,47,50),(0x1953f,47,51),(0x48f6d,49,50),(0x1bcf7,50,51),(0x3d3b2d,51,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(719,![19,-23,-9,0,-26,16,18,39,15,4,-9,-24,-40]),(469,![23,-9,-31,0,22,-3,-40,-2,6,-5,8,-2,-11]),(1837,![7,-1,-13,0,-5,-11,9,1,-2,40,9,25,-4]),(257,![35,31,14,0,-35,-14,-14,22,-40,-27,28,17,-6]),(12998,![2,1,0,0,-2,2,-1,3,1,1,-2,-1,-4]),(913,![18,12,4,0,-22,17,-7,29,7,9,-21,-8,-40]),(738,![0,0,2,0,6,-30,-40,31,12,16,26,3,4]),(57577,![1,-1,-2,0,3,0,-2,0,2,-4,-2,1,-1]),(28944,![1,-1,1,0,1,1,-1,3,-4,-2,-1,-4,2])]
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
theorem conclusion : AffineWireTree.Solves t1121 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1121

namespace W113Vega13.C08.N1122
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1122
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1122.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x329a37133933736d,0x1000200111100,[.raw 2 0x1fff55f 10 0x1300201330209020706]⟩,⟨2,0xdd627cfa29bfa681,0x1000210111100,[.raw 2 0x1ff755f 10 0x1300207040133020904]⟩,⟨2,0x11b8897ee64acc54e,0x2001100111000,[.raw 2 0x3f5f57f 12 0x1350201340133012c020b08]⟩,⟨2,0xce7a3c5611adf704,0x1201011010011,[.raw 2 0x1f75df5 6 0x13102012f02]⟩,⟨2,0x8e046c15aa8f2a96,0x110110201100,[.raw 2 0x35d7f5f 12 0x12f02070401320131012e06]⟩,⟨2,0x50644ee9d7c40931,0x1001200111100,[.raw 2 0x1f7f55f 21 0x14351432012b081802140a11080e2d0f0133020704]⟩,⟨2,0x81eed155c9287a2e,0x1001010111102,[.raw 2 0x1f7755f 31 0x1934192f062b0128019623141f141a461814161412280e320301e119013302]⟩,⟨2,0x6dbcaa7528134f35,0x1001210111100,[.raw 2 0x1f7755f 24 0x12a0229032614210a1f1e1a66180a140a12029813013302]⟩,⟨2,0x3a6f710245817da8,0x110110201110,[.raw 2 0x35d7f57 8 0x127020b04012e02]⟩,⟨2,0x49a7a205c7a1b0c,0x10110201110,[.raw 2 0x3dd7f57 8 0x12702012e020b04]⟩,⟨2,0x86d77cd6764dc6aa,0x2110011000111,[.raw 2 0x35f5fd5 12 0x1340133012c020b08013502]⟩,⟨2,0x31b6f24acfa3f08,0x210100101100,[.raw 2 0x3ddf75f 6 0x12f02013102]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1122.length) := [(0x52ab8cb1b168d15b4,1,14),(0x1dd5a0d5f44c9fa38,3,13),(0x825b5ba3ade104ff8,3,15),(0x787ed03878a89803c,3,16),(0x8e1612c90a22523bc,3,25),(0xe9372c481817bcec,3,30),(0x5fad4a97098b8bbe0,3,31),(0x1fc4d44b796f770,3,40),(0xedc5c683b05f22de,3,43),(0xd6b8d482ba1dcfa30,3,44),(0x113a1d964dba092dfe,3,48),(0x104d71a740c70bbf84,3,52),(0xe0a7a4d5c85f7b4,7,24),(0x115d186449ae71920,9,9),(0x1e7f88fc5eddbed34,9,25),(0xd43ebf6276448cc0e,11,47),(0x6691f3e38ac70e9a8,11,48),(0xa75f83048ebeafc4,13,13),(0x1cfa224399cfa5fec,13,35),(0x75fe8867bc774e,13,43),(0xd044357ed6952ce4,13,44),(0x21a25d1a267e618fc,13,47),(0x3afade4da641d6da,13,53),(0x108aacb348adc7d80,14,32),(0x205cafc08cd62ced4,14,35),(0x8a82fa97104c2b6,14,43),(0x36182397fa3c01d70,14,49),(0x257db14937dbf1bfc,15,35),(0x904e84ef757b3c0c,16,35),(0x1bbb17ca0279e536,17,53),(0x1d46d8b5e17ed0230,21,35),(0xb539704f2e13abdc,22,24),(0x12dfe194b2588d450,23,35),(0x12b0c88eff45e934,24,24),(0x3532003216c67d82c,24,25),(0xf7dbbf3c9d5b67c,24,27),(0x78506e11283b91aae,24,44),(0x66db35a93e8efde38,24,47),(0x60b4925a072daa42a,24,53),(0x61bad907f2ef69c0,25,25),(0x304953243752afc24,25,35),(0x42c593dda20d4c8a0,26,35),(0x6e4e271d716fe592,26,49),(0x3082ffd586b2e76b4,29,53),(0x4da774581ed119d0,30,51),(0x2712b636f348064c,32,32),(0x1629121c8ef9ea10,32,44),(0x1f38df3c79d71f9c2,32,47),(0xb1aa41ef0ed38cd6,32,51),(0x323010997ffa40336,32,53),(0x60409d8a014ca78a8,33,35),(0x374af018aea4fb58,35,42),(0x865657e975e1fd08c,35,44),(0x233c1d80b10a882,38,43),(0x20c13bdba8a29175,38,44),(0x42f497f120fa542,38,50),(0x1306f2c31f86900,40,43),(0xeafddb72f1732ca,40,50),(0x806590392cd13c,43,43),(0x3f00ce209724f48,43,46),(0x134a57d78b914dd6,43,49),(0x102adaea2b7683602,43,51),(0x6d2f65f5f9f763cb,43,53),(0x69cf4de3ada0f6820,44,44),(0x47e719f601d73325d,44,47),(0x4553bb790630bd07,44,48),(0x67100137bd67e5766,44,49),(0xc4e28425d8537c10,46,52),(0x26a09e74c7076d7a6,47,49),(0x48d8e430005280b50,47,50),(0x62019cf624de4d8b0,48,48),(0x3d9adc5568d98c10d,48,49),(0xd962bd58065415c,49,49),(0x9b109c21c1d3464bb,49,51),(0x118291b22d0c4b0e9a,49,53),(0x15cf48b1e99f834ee8,50,51),(0x7f8163be76c898811,50,53),(0x452d66f0c33079d7f,51,52),(0x26fad1af67de4f8c4,52,53)]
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
theorem conclusion : AffineWireTree.Solves t1122 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1122

namespace W113Vega13.C08.N1123
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1123
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1123.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,69945,0x1000200111100,[.raw 2 0x1fff55f 10 0x1300201330209020706]⟩,⟨2,0x23e20,0x1000210111100,[.raw 2 0x1ff755f 10 0x1300207040133020904]⟩,⟨2,0x329d3,0x1201011010011,[.raw 2 0x1f75df5 6 0x13102012f02]⟩,⟨2,9058,0x1001011210001,[.raw 2 0x1f75dfd 12 0x12e02070401320131012f06]⟩,⟨2,0x3c7c5,0x2110010000111,[.raw 2 0x35f7fd5 10 0x131012f012c06012d02]⟩,⟨2,49752,0x1101011010021,[.raw 2 0x1775dfd 6 0x13102013202]⟩,⟨2,38359,0x1101011210001,[.raw 2 0x1775dfd 12 0x131012f012e020708013202]⟩,⟨2,0x1b4a5,0x1001200111100,[.raw 2 0x1f7f55f 10 0x1300209040133020704]⟩,⟨2,608,0x1001210110100,[.raw 2 0x1f775df 17 0x534022002190418020e050b0133020304]⟩,⟨2,16695,0x1001210111100,[.raw 2 0x1f7755f 26 0x12a01290128032614210a1f1e1a66180a140a13029815013302]⟩,⟨2,5348,0x110201000011,[.raw 2 0x35fdff5 26 0x13302012a01290128032614210a1f1e1a66180a140a13029815]⟩,⟨2,56320,0x110101201100,[.raw 2 0x35ddf5f 19 0x12f02060405340a22021a04190218020d0f0d]⟩,⟨2,40095,0x2101101111000,[.raw 2 0x375d57f 10 0x131012f012d06012c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1123.length) := [(12417,0,0),(24091,0,1),(23497,0,2),(23455,0,3),(24135,0,4),(23596,0,5),(23046,0,6),(23378,0,7),(23623,0,8),(23388,0,9),(23454,0,10),(23378,0,11),(23346,0,12),(11687,1,1),(23691,1,2),(23626,1,3),(24371,1,4),(23786,1,5),(23399,1,6),(23694,1,7),(23739,1,8),(23630,1,9),(23665,1,10),(23617,1,11),(23614,1,12),(0x32aacd,1,46),(0xef05c,1,47),(0x3a293b,1,52),(11943,2,2),(23872,2,3),(23649,2,4),(23805,2,5),(24075,2,6),(23848,2,7),(23798,2,8),(23847,2,9),(23872,2,10),(23915,2,11),(23872,2,12),(11931,3,3),(23689,3,4),(23868,3,5),(23831,3,6),(23879,3,7),(23874,3,8),(23818,3,9),(23886,3,10),(23896,3,11),(23870,3,12),(0x59454,3,13),(0xa963c,3,15),(0x2e54d,3,16),(0xac24d,3,19),(0xd821e,3,25),(0x78aa7,3,26),(0x534b0,3,30),(0x11cb4c,3,33),(0x1845c0,3,39),(0x2cce5,3,43),(0x260d17,3,44),(0x1a4443,3,49),(11706,4,4),(23712,4,5),(23570,4,6),(23582,4,7),(23771,4,8),(23658,4,9),(23653,4,10),(23684,4,11),(23598,4,12),(11869,5,5),(24101,5,6),(23899,5,7),(23716,5,8),(23919,5,9),(23824,5,10),(23853,5,11),(23959,5,12),(12022,6,6),(23652,6,7),(24140,6,8),(23770,6,9),(24000,6,10),(24082,6,11),(23596,6,12),(12001,7,7),(23860,7,8),(23942,7,9),(23859,7,10),(23796,7,11),(23990,7,12),(0x1a4be,7,25),(0xaf693,7,44),(11863,8,8),(23843,8,9),(23843,8,10),(23914,8,11),(23920,8,12),(0x2bc5e6,9,9),(23862,9,10),(23815,9,11),(23946,9,12),(0x165511,9,25),(0xf1f07,9,50),(11944,10,10),(23896,10,11),(23879,10,12),(11968,11,11),(23788,11,12),(0x57a7b,11,47),(0x101c86,11,49),(0x18a821,11,52),(11962,12,12),(0x60f52,13,14),(20528,13,46),(0x1d59f,14,24),(0x2ac57,14,32),(0xb2d40,14,35),(0x312db,14,50),(0xcef1f,14,52),(0xd1208,15,35),(49500,16,24),(0x19481,17,24),(32799,17,48),(39982,22,35),(0x2564f,24,30),(86992,24,35),(0x1b0896,24,44),(0x116873,24,45),(0xc5f5e,24,49),(0x6774d,24,52),(0x3073a,25,25),(9714,25,43),(38215,25,44),(0x22818,26,35),(3738,26,38),(0xa541b,30,52),(0x3d7f2,31,35),(0x3a919,31,44),(0x610bc,31,49),(28733,32,46),(0xb4e86,32,52),(0x5e26d,33,35),(57819,35,43),(0x2744e3,35,44),(0xffb67,35,47),(0x1480de,35,48),(99824,35,52),(0xc884e,37,50),(8617,38,43),(10620,43,44),(71448,43,45),(73225,43,46),(18213,43,51),(0x40285,43,52),(0xecbe9,44,44),(0xcece9,44,49),(0xf7711,44,52),(0x3b58f,45,50),(0x1d02f0,46,49),(57683,47,49),(0x340ad,48,48),(0x32c0f,48,49),(0x118d27,49,52),(0x125f59,50,51)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x273b0,![2,-1,-1,0,-2,1,1,3,1,0,0,-2,-4]),(4694,![13,6,-14,0,4,-4,-40,20,-4,6,-6,-18,18]),(109,![39,28,-16,0,12,-32,40,2,-32,3,-8,-4,13])]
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
theorem conclusion : AffineWireTree.Solves t1123 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1123

namespace W113Vega13.C08
open QuadraticCertificate FlatCases
theorem solve1123 : AffineWireTree.Solves t1123 goal := N1123.conclusion
theorem solve1122 : AffineWireTree.Solves t1122 goal := N1122.conclusion
theorem solve1121 : AffineWireTree.Solves t1121 goal := N1121.conclusion
theorem solve1120 : AffineWireTree.Solves t1120 goal := AffineWireTree.combine t1120 l1120 goal solve1121 solve1122
theorem solve1119 : AffineWireTree.Solves t1119 goal := AffineWireTree.combine t1119 l1119 goal solve1120 solve1123
theorem solve1118 : AffineWireTree.Solves t1118 goal := N1118.conclusion
theorem solve1117 : AffineWireTree.Solves t1117 goal := N1117.conclusion
theorem solve1116 : AffineWireTree.Solves t1116 goal := AffineWireTree.combine t1116 l1116 goal solve1117 solve1118
theorem solve1115 : AffineWireTree.Solves t1115 goal := N1115.conclusion
theorem solve1114 : AffineWireTree.Solves t1114 goal := N1114.conclusion
theorem solve1113 : AffineWireTree.Solves t1113 goal := AffineWireTree.combine t1113 l1113 goal solve1114 solve1115
theorem solve1112 : AffineWireTree.Solves t1112 goal := N1112.conclusion
theorem solve1111 : AffineWireTree.Solves t1111 goal := N1111.conclusion
theorem solve1110 : AffineWireTree.Solves t1110 goal := AffineWireTree.combine t1110 l1110 goal solve1111 solve1112
theorem solve1109 : AffineWireTree.Solves t1109 goal := AffineWireTree.combine t1109 l1109 goal solve1110 solve1113
theorem solve1108 : AffineWireTree.Solves t1108 goal := N1108.conclusion
theorem solve1107 : AffineWireTree.Solves t1107 goal := N1107.conclusion
theorem solve1106 : AffineWireTree.Solves t1106 goal := AffineWireTree.combine t1106 l1106 goal solve1107 solve1108
theorem solve1105 : AffineWireTree.Solves t1105 goal := AffineWireTree.combine t1105 l1105 goal solve1106 solve1109
theorem solve1104 : AffineWireTree.Solves t1104 goal := N1104.conclusion
theorem solve1103 : AffineWireTree.Solves t1103 goal := AffineWireTree.combine t1103 l1103 goal solve1104 solve1105
theorem solve1102 : AffineWireTree.Solves t1102 goal := AffineWireTree.combine t1102 l1102 goal solve1103 solve1116
theorem solve1101 : AffineWireTree.Solves t1101 goal := N1101.conclusion
theorem solve1100 : AffineWireTree.Solves t1100 goal := N1100.conclusion
theorem solve1099 : AffineWireTree.Solves t1099 goal := N1099.conclusion
theorem solve1098 : AffineWireTree.Solves t1098 goal := AffineWireTree.combine t1098 l1098 goal solve1099 solve1100
theorem solve1097 : AffineWireTree.Solves t1097 goal := AffineWireTree.combine t1097 l1097 goal solve1098 solve1101
theorem solve1096 : AffineWireTree.Solves t1096 goal := N1096.conclusion
theorem solve1095 : AffineWireTree.Solves t1095 goal := N1095.conclusion
theorem solve1094 : AffineWireTree.Solves t1094 goal := AffineWireTree.combine t1094 l1094 goal solve1095 solve1096
theorem solve1093 : AffineWireTree.Solves t1093 goal := AffineWireTree.combine t1093 l1093 goal solve1094 solve1097
theorem solve1092 : AffineWireTree.Solves t1092 goal := N1092.conclusion
theorem solve1091 : AffineWireTree.Solves t1091 goal := N1091.conclusion
theorem solve1090 : AffineWireTree.Solves t1090 goal := N1090.conclusion
theorem solve1089 : AffineWireTree.Solves t1089 goal := N1089.conclusion
theorem solve1088 : AffineWireTree.Solves t1088 goal := AffineWireTree.combine t1088 l1088 goal solve1089 solve1090
theorem solve1087 : AffineWireTree.Solves t1087 goal := AffineWireTree.combine t1087 l1087 goal solve1088 solve1091
theorem solve1086 : AffineWireTree.Solves t1086 goal := AffineWireTree.combine t1086 l1086 goal solve1087 solve1092
theorem solve1085 : AffineWireTree.Solves t1085 goal := AffineWireTree.combine t1085 l1085 goal solve1086 solve1093
theorem solve1084 : AffineWireTree.Solves t1084 goal := N1084.conclusion
theorem solve1083 : AffineWireTree.Solves t1083 goal := AffineWireTree.combine t1083 l1083 goal solve1084 solve1085
theorem solve1082 : AffineWireTree.Solves t1082 goal := N1082.conclusion
theorem solve1081 : AffineWireTree.Solves t1081 goal := N1081.conclusion
theorem solve1080 : AffineWireTree.Solves t1080 goal := AffineWireTree.combine t1080 l1080 goal solve1081 solve1082
theorem solve1079 : AffineWireTree.Solves t1079 goal := N1079.conclusion
theorem solve1078 : AffineWireTree.Solves t1078 goal := AffineWireTree.combine t1078 l1078 goal solve1079 solve1080
theorem solve1077 : AffineWireTree.Solves t1077 goal := AffineWireTree.combine t1077 l1077 goal solve1078 solve1083
theorem solve1076 : AffineWireTree.Solves t1076 goal := N1076.conclusion
theorem solve1075 : AffineWireTree.Solves t1075 goal := AffineWireTree.combine t1075 l1075 goal solve1076 solve1077
theorem solve1074 : AffineWireTree.Solves t1074 goal := AffineWireTree.combine t1074 l1074 goal solve1075 solve1102
theorem solve1073 : AffineWireTree.Solves t1073 goal := N1073.conclusion
theorem solve1072 : AffineWireTree.Solves t1072 goal := N1072.conclusion
theorem solve1071 : AffineWireTree.Solves t1071 goal := N1071.conclusion
theorem solve1070 : AffineWireTree.Solves t1070 goal := N1070.conclusion
theorem solve1069 : AffineWireTree.Solves t1069 goal := AffineWireTree.combine t1069 l1069 goal solve1070 solve1071
theorem solve1068 : AffineWireTree.Solves t1068 goal := AffineWireTree.combine t1068 l1068 goal solve1069 solve1072
theorem solve1067 : AffineWireTree.Solves t1067 goal := N1067.conclusion
theorem solve1066 : AffineWireTree.Solves t1066 goal := N1066.conclusion
theorem solve1065 : AffineWireTree.Solves t1065 goal := N1065.conclusion
theorem solve1064 : AffineWireTree.Solves t1064 goal := AffineWireTree.combine t1064 l1064 goal solve1065 solve1066
theorem solve1063 : AffineWireTree.Solves t1063 goal := AffineWireTree.combine t1063 l1063 goal solve1064 solve1067
theorem solve1062 : AffineWireTree.Solves t1062 goal := AffineWireTree.combine t1062 l1062 goal solve1063 solve1068
theorem solve1061 : AffineWireTree.Solves t1061 goal := AffineWireTree.combine t1061 l1061 goal solve1062 solve1073
theorem solve1060 : AffineWireTree.Solves t1060 goal := AffineWireTree.combine t1060 l1060 goal solve1061 solve1074
theorem solve1059 : AffineWireTree.Solves t1059 goal := AffineWireTree.combine t1059 l1059 goal solve1060 solve1119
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

theorem solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1_H1_R1.H3 := by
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
    have v911 : Valid t911 x := by
      refine push_valid 38 t643 ⟨negLinear l643, true⟩ x v643 ?_
      change 0 < evalLinear (negLinear l643) x
      rw [evalLinear_neg, e643]
      exact neg_pos.mpr (hneg 4819 (by decide))
    have e911 : evalLinear l911 x = signedMass w 4412 := eval_mask w 4412 l911 (by decide +kernel)
    have v912 : Valid t912 x := by
      refine push_valid 38 t911 ⟨l911, false⟩ x v911 ?_
      change 0 ≤ evalLinear l911 x
      rw [e911]
      exact hpos 4412 (by decide)
    have e912 : evalLinear l912 x = signedMass w 6867 := eval_mask w 6867 l912 (by decide +kernel)
    have v913 : Valid t913 x := by
      refine push_valid 38 t912 ⟨l912, false⟩ x v912 ?_
      change 0 ≤ evalLinear l912 x
      rw [e912]
      exact hpos 6867 (by decide)
    have e913 : evalLinear l913 x = signedMass w 6865 := eval_mask w 6865 l913 (by decide +kernel)
    have v1059 : Valid t1059 x := by
      refine push_valid 38 t913 ⟨negLinear l913, true⟩ x v913 ?_
      change 0 < evalLinear (negLinear l913) x
      rw [evalLinear_neg, e913]
      exact neg_pos.mpr (hneg 6865 (by decide))
    exact solve1059 x (fun j => hw.nonneg _) (weights_mass w hw) v1059
  obtain ⟨s, h0, hm, he⟩ := hs
  refine ⟨s, h0, hm, ?_⟩
  rw [quadratic_eq_classical] at he
  exact he
end W113Vega13.PhysicalCase

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1_H1_R1.H3 := W113Vega13.PhysicalCase.solution
