import OMAReductions.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1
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
def t7441 := AffineClosure.negative t5985 l5985
def l7441 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,-1,1,1,1]
def t8427 := AffineClosure.negative t7441 l7441
def l8427 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,-1]
def t8428 := AffineClosure.positive t8427 l8427
def l8428 : Linear 13 := ![-1,-1,-1,1,1,1,-1,1,-1,1,-1,-1,1]
def t8429 := AffineClosure.positive t8428 l8428
def l8429 : Linear 13 := ![-1,1,1,-1,-1,1,-1,1,-1,-1,1,-1,1]
def t8430 := AffineClosure.positive t8429 l8429
def l8430 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,1,-1,1]
def t8431 := AffineClosure.positive t8430 l8430
def l8431 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,1]
def t8432 := AffineClosure.positive t8431 l8431
def t8433 := AffineClosure.negative t8431 l8431
def t8434 := AffineClosure.negative t8430 l8430
def l8434 : Linear 13 := ![-1,-1,-1,1,1,1,-1,1,-1,1,-1,-1,-1]
def t8435 := AffineClosure.positive t8434 l8434
def l8435 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,1,-1,-1,1]
def t8436 := AffineClosure.positive t8435 l8435
def t8437 := AffineClosure.negative t8435 l8435
def l8437 : Linear 13 := ![-1,-1,1,1,1,-1,1,-1,1,-1,1,1,-1]
def t8438 := AffineClosure.positive t8437 l8437
def t8439 := AffineClosure.negative t8437 l8437
def t8440 := AffineClosure.negative t8434 l8434
def l8440 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,1,1,-1,1]
def t8441 := AffineClosure.positive t8440 l8440
def t8442 := AffineClosure.negative t8440 l8440
def l8442 : Linear 13 := ![-1,1,1,1,-1,-1,1,-1,1,-1,1,1,1]
def t8443 := AffineClosure.positive t8442 l8442
def t8444 := AffineClosure.negative t8442 l8442
def t8445 := AffineClosure.negative t8429 l8429
def l8445 : Linear 13 := ![-1,-1,-1,1,1,1,-1,1,-1,1,-1,-1,-1]
def t8446 := AffineClosure.positive t8445 l8445
def l8446 : Linear 13 := ![-1,-1,1,1,1,-1,1,-1,1,-1,1,1,-1]
def t8447 := AffineClosure.positive t8446 l8446
def l8447 : Linear 13 := ![1,1,-1,-1,-1,-1,1,1,-1,-1,1,1,-1]
def t8448 := AffineClosure.positive t8447 l8447
def t8449 := AffineClosure.negative t8447 l8447
def l8449 : Linear 13 := ![1,1,-1,-1,-1,-1,1,1,-1,-1,1,1,1]
def t8450 := AffineClosure.positive t8449 l8449
def t8451 := AffineClosure.negative t8449 l8449
def l8451 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,-1,1,1,1]
def t8452 := AffineClosure.positive t8451 l8451
def t8453 := AffineClosure.negative t8451 l8451
def t8454 := AffineClosure.negative t8446 l8446
def l8454 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,-1,1,1,-1]
def t8455 := AffineClosure.positive t8454 l8454
def t8456 := AffineClosure.negative t8454 l8454
def t8457 := AffineClosure.negative t8445 l8445
def l8457 : Linear 13 := ![-1,-1,1,1,1,-1,1,-1,1,-1,1,1,-1]
def t8458 := AffineClosure.positive t8457 l8457
def t8459 := AffineClosure.negative t8457 l8457
def l8459 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,-1,1,1,1]
def t8460 := AffineClosure.positive t8459 l8459
def t8461 := AffineClosure.negative t8459 l8459
end W113Vega13.C00

namespace W113Vega13.C00.N8432
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8432
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8432.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x20b2a,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13402012b020604]⟩,⟨2,0x33939,0x110020000111,[.raw 2 0x35fffd5 29 0x1300202de310b27042602de242821461d281946186e1703f40604f115]⟩,⟨2,46010,0x1001020111000,[.raw 2 0x1f7f57f 25 0x131022330012a01265a240a2104200e1f121b0e19040e7315]⟩,⟨2,0x1bf13,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x2712d,0x1001010121000,[.raw 2 0x1f7777f 21 0x13102053405300a2402210220021d021902110a11]⟩,⟨2,49074,0x100100111200,[.raw 2 0x37df57f 8 0x12b020134020604]⟩,⟨2,89214,0x110101020111,[.raw 2 0x35ddfd5 21 0x53405300a2402210220021d021902110a11013102]⟩,⟨2,0x2ea6a,0x1010010200110,[.raw 2 0x1df7fd7 17 0x132020530052f0220021d021704120a0d]⟩,⟨2,4938,0x110101201110,[.raw 2 0x35ddf57 10 0x12e0206020106012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8432.length) := [(28277,0,0),(58272,0,1),(57869,0,2),(57843,0,3),(58630,0,4),(57854,0,5),(58173,0,6),(57399,0,7),(57776,0,8),(57761,0,9),(58634,0,10),(57230,0,11),(57748,0,12),(0x6a4b9,0,29),(0x45685,0,49),(28828,1,1),(57792,1,2),(57804,1,3),(57524,1,4),(57833,1,5),(57739,1,6),(57984,1,7),(57864,1,8),(57901,1,9),(57678,1,10),(57840,1,11),(57751,1,12),(28888,2,2),(57798,2,3),(57850,2,4),(57802,2,5),(57814,2,6),(57813,2,7),(57842,2,8),(57802,2,9),(57848,2,10),(57796,2,11),(0x4505ca,2,12),(0xfcae8,2,29),(67198,2,39),(0x1145dc,2,50),(28911,3,3),(57808,3,4),(57830,3,5),(0x71061a,3,6),(57821,3,7),(57842,3,8),(57818,3,9),(57796,3,10),(57826,3,11),(0x64938,3,12),(0x788d6,3,25),(0x8f924,3,33),(0x4fdc71,3,48),(0x68173,3,49),(0x40494,3,52),(28634,4,4),(57799,4,5),(57571,4,6),(58142,4,7),(57835,4,8),(57914,4,9),(57318,4,10),(58144,4,11),(57913,4,12),(28908,5,5),(57801,5,6),(57833,5,7),(57799,5,8),(57805,5,9),(57741,5,10),(57869,5,11),(57866,5,12),(28870,6,6),(57946,6,7),(57834,6,8),(57805,6,9),(57579,6,10),(58041,6,11),(57868,6,12),(0x3386d,6,29),(0xac133e,6,36),(84770,6,39),(0x9f87c,6,46),(0x1e3f97,6,47),(0xa024b,6,49),(57350,6,50),(28807,7,7),(57817,7,8),(57757,7,9),(58068,7,10),(57664,7,11),(57785,7,12),(28900,8,8),(57773,8,9),(57771,8,10),(57945,8,11),(57864,8,12),(28893,9,9),(57830,9,10),(57826,9,11),(57829,9,12),(28593,10,10),(58412,10,11),(57908,10,12),(0x6ce6f,10,36),(28676,11,11),(57672,11,12),(0x10ad49,12,12),(0x4140d,12,26),(0xa7668,12,33),(0x5aeb7,12,36),(0x11b9aa,12,43),(0xe8a99,12,48),(0x2c1a9,12,49),(0x4ea1c7,12,52),(0x4eb3d,13,36),(0x2be42,14,47),(72761,17,47),(0x603c6,18,36),(48500,18,49),(0x68272,20,36),(0x1c1bd,21,50),(58410,22,25),(0x93dff,22,36),(58189,22,49),(0x985e7,23,49),(0x425d2,24,46),(90308,24,47),(5494,24,50),(59065,25,46),(14585,25,49),(58124,25,50),(0x18f8e,25,52),(0x1cfb7,29,33),(0xa65bf,29,36),(0x3a572,29,47),(0x4bdc8,29,48),(0x480cb,29,50),(519,29,51),(0x5bbeb,29,52),(0x2b9f4,32,47),(0x4e7fa,32,50),(0x69f84,33,46),(0x68171,33,50),(0x290164,36,49),(0xe6474,36,51),(0x1ba570,36,52),(3735,38,47),(2538,39,48),(19230,39,52),(0x23820,43,46),(0x3eef7,44,48),(0x1b4ec2,44,52),(0x555ae,45,47),(0x3c8f9,45,50),(0xd56f4,46,48),(0xb1908,47,49),(0x60310,47,50),(0x91b17,47,51),(0x16f7c2,47,52),(0xdde76,48,50),(0x9494c,49,52),(51045,50,52)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1177,![17,-31,-8,-2,-14,8,3,12,17,13,24,-40,-15]),(46938,![2,0,-3,4,2,0,-1,1,-3,-3,2,0,-2]),(1301,![40,-11,0,-1,-26,-2,-12,14,-1,3,-27,20,4]),(49326,![1,2,0,3,0,1,4,0,2,-2,-2,-3,3]),(0x415ea,![3,-1,-3,-2,3,-2,4,-2,-1,3,0,1,0])]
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
theorem conclusion : AffineWireTree.Solves t8432 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8432

namespace W113Vega13.C00.N8433
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8433
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8433.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x2f4af891f188ccf700032c,0x210010000111,[.raw 2 0x3df7fd5 30 0x13002553414335531052708211a1d0818081332122211100d5a0c02a719]⟩,⟨2,0xd7a02ecd333e9726bf1b4,0x1201101111000,[.raw 2 0x1f5d57f 30 0x553414335531052708211a1d0818081332122211100d5a0c02a719013002]⟩,⟨2,0x4c1c8afc2e131a8d108334,0x1001010121000,[.raw 2 0x1f7777f 25 0x1310205330a30142404210220061d04190211020e14021915]⟩,⟨2,0x14d36951b821cd4493c684,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0xe66ae65277b1a8cd5af54,0x1011010200111,[.raw 2 0x1d77fd5 40 0x2933302f732029330642e02f72d212a072602841d01dc1a281802f216019615280e0f9e1b013402]⟩,⟨2,0x3e459c57186fc878aa3770,0x110101020111,[.raw 2 0x35ddfd5 25 0x5330a30142404210220061d04190211020e14021915013102]⟩,⟨2,0x12a503c15bb40a77083182,0x1001120111000,[.raw 2 0x1f5f57f 21 0xf31052c1424021d041802140212140f0130020604]⟩,⟨2,0x4227c3307d746bdaff962,0x201101111000,[.raw 2 0x3f5d57f 23 0xa340531052f052e052c041d0217041114110130020c04]⟩,⟨2,0xafce7d88e678be0b8cae2,0x110021000111,[.raw 2 0x35fdfd5 21 0x1300206040f31052c1424021d041802140212140f]⟩,⟨2,0x270eb7761ab7d8714b5376,0x100101211000,[.raw 2 0x37ddd7f 40 0x1340202933302f732029330642e02f72d212a072602841d01dc1a281802f216019615280e0f9e1b]⟩,⟨2,0x1332820ecf0a97f19a3736,0x1011010200110,[.raw 2 0x1d77fd7 10 0x1320209040134020004]⟩,⟨2,0x181b26937d89acf41c94a6,0x1010010200110,[.raw 2 0x1df7fd7 19 0x132020534052f052d0221021c021b04120f0f]⟩,⟨2,0x38907301ce9ec91fdf68e,0x101101211001,[.raw 2 0x375dd7d 19 0x534052f052d0221021c021b04120f0f013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8433.length) := [(0xae035296fd1ff318d0235c,0,3),(0x38486fc339da3cbe6c29fb6,0,49),(0x1c7bbf20c4a98857fc8d1f4,2,29),(0x1f2607398ffca0ca2c744e2,2,46),(0x15bc09747be3ef6cd3d0406,2,47),(0x1d523c8d63b80f9475c5d0,3,14),(0x10b5a8c068efd7a150dbe60,3,25),(0x105d63bf90eb2c6ee33df00,3,31),(0xd9a407a806fd26ef698ff0,3,33),(0x6d3aa3d059664b0bd20d728,3,48),(0x4a24523a81dedda3137220,6,36),(0xc2d700ea4dda6a1c6ef76,6,46),(0xb9916857ba74f0d8b4ae7a,6,47),(0x2c7b050ca299fcf388a910,12,14),(0xaa2b3bebb1e8a46f9bf7c0,12,17),(0x50b734b83315adc883e22c,12,18),(0xb0855b7b8555618891991c,12,23),(0xd6f6c9328724246f264c98,12,26),(0x29c46a00362b07e1c5a6730,12,33),(0x723a2d0edba5bcce776600,12,51),(0x1d6901c9b753ff26de3d30,14,29),(0x743fc286b94efc20165be4,14,36),(0x7d17688b363e32759a854,14,46),(0xa7f8327713f41a9c5b5be,14,48),(0x1584530f55c5b8e225b1328,14,50),(0x14325f60f0ae24d4144188,17,17),(0x2b63b455fbc9800ac64454,17,29),(0x3f649f4a6c6e155441ae66,17,46),(0x45f975d22c8fc7f359c96,17,47),(0x24b8a9520df1b316f7c8c,17,51),(0xdf616f07c3740374e45d4,18,18),(0x5577f2f6a18f7c6e6d1c08,18,49),(0x5d36caee8c22de410cf8e4,21,29),(0x2d693f98473cd191e95868,21,36),(0x76e17f1998143da7f26ac,21,47),(0x8eddc30f137c0bf549edd0,22,36),(0x32b89faa33674aa67b325a,22,48),(0xadc270b1bdd92dbeadc260,22,50),(0x48bceab6788dc6f7359452,23,49),(0x2f3eccb296e549545c162,24,39),(0x1e9cf4c56f50ae47c76e76,24,46),(0x21b138d37bae2096349b52,24,47),(0x5f57aba166d343f7d6fe06,24,49),(0x7351aa59ad2a96f90b0ce4,24,50),(0x1796e890aeaad0e5989748,25,46),(0x6b86888fc23db527f9bb8,26,29),(0x863e180166478c47424be,27,46),(0x2b373399fcb5b7aebfb7e0,29,29),(0x54103d52ff718704e2a988,29,33),(0x34f0f71c0fc9366c9726,29,42),(0x26c79ac01bfc531dc02282,29,47),(0x2ef89214ebb7a65f47d598,29,48),(0x61e3ed00c4a80dbbed4db0,29,50),(0x69368c6e42486de8da5f86,29,51),(0xad00fbdcd21291ac8ee32,31,50),(0x1241326555da1d134a0a6dc,32,36),(0x20f77e60f0a27da6460e98,32,46),(0x2ebfcb7ac3453abd4fb71e,32,47),(0x8b86f40d2f9a952a8f6630,33,46),(0x7c17345a3fe502505b63c0,33,50),(0x9f14d8a72d277abcc793e4,35,36),(0xb2e0e4befbe4694b86acd2,36,47),(0xf9c6a7bf6f43ddae4da852,36,50),(0x19ffe315359b388f2a776da,36,51),(0x101c84b96121e92d11d10,39,51),(0x2874496c1f212d0c59541d,45,46),(0x87896c14d984a80738d273,45,47),(0x138127f5570c559c32ea1d5,47,50),(0xe201d34d11b5f089bc2c53,47,51),(0x6db699133085d389e8ba0,49,51),(0x116fab61f9cfed9be08c331,50,51),(0x768a6b4cdfaa8780adae62,51,51),(0x5bc4142a46b2d364ebeb25,51,52)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0xf1fe712f872c088cb0430,![4,0,-2,2,0,2,1,-1,-2,-1,2,-2,-1]),(0x4da1d3c8e200c25a5b78,![1,27,17,13,15,8,11,-40,-16,6,-15,11,4]),(0xa2cfdbf66ee345458adc8,![3,-2,-4,-1,3,4,-4,-3,1,2,0,-3,1]),(0x52fc366fc5b821b72da4,![16,-22,-40,3,-2,10,-14,22,13,15,0,-19,-4]),(0x4b0fc0e95971d2795d40,![9,29,14,-20,-8,-14,-40,17,-3,-6,23,-21,-8])]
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
theorem conclusion : AffineWireTree.Solves t8433 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8433

namespace W113Vega13.C00.N8436
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8436
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8436.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x1f8b7,0x210010000111,[.raw 2 0x3df7fd5 27 0x13002053305320a31052e0a24041d021204110a0c0a060a030f17]⟩,⟨2,14047,0x1210010000111,[.raw 2 0x1df7fd5 27 0x130020c0405330a31052f052e0a240220041d021202110a060f15]⟩,⟨2,0x20219,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x2b1f3,0x110101020111,[.raw 2 0x35ddfd5 25 0x532052d052b142406210220061d0219040e14021915013102]⟩,⟨2,0x2f372,0x1201101111000,[.raw 2 0x1f5d57f 27 0x53305320a31052e0a24041d021204110a0c0a060a030f17013002]⟩,⟨2,0x32f6e,0x1001010121000,[.raw 2 0x1f7777f 25 0x131020532052d052b142406210220061d0219040e14021915]⟩,⟨2,88124,0x1010010201110,[.raw 2 0x1df7f57 27 0x1320203040a351433052e0f2d052b14240620061d041504121915]⟩,⟨2,58242,0x1010010101120,[.raw 2 0x1df775f 23 0x1320203040a350f33052b0a240221061d02190a0c1411]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8436.length) := [(13836,0,0),(27147,0,1),(26643,0,2),(27138,0,3),(27275,0,4),(28003,0,5),(27028,0,6),(26362,0,7),(26596,0,8),(26800,0,9),(27419,0,10),(26787,0,11),(27039,0,12),(0x43906,0,46),(13781,1,1),(27284,1,2),(27723,1,3),(27178,1,4),(26970,1,5),(27227,1,6),(26901,1,7),(26959,1,8),(26645,1,9),(26978,1,10),(26866,1,11),(27017,1,12),(13767,2,2),(28062,2,3),(26815,2,4),(25980,2,5),(27075,2,6),(27964,2,7),(27385,2,8),(26761,2,9),(26740,2,10),(26832,2,11),(27002,2,12),(0x467be,2,29),(22356,2,46),(12950,3,3),(27044,3,4),(26781,3,5),(27497,3,6),(25595,3,7),(27199,3,8),(28124,3,9),(27785,3,10),(27127,3,11),(0x8eac9a,3,12),(0x99a7c,3,32),(0x142075,3,33),(0x2a17de,3,45),(0x5bcdb,3,46),(0x3b3138,3,48),(0xb654d,3,50),(13616,4,4),(27759,4,5),(27182,4,6),(26596,4,7),(26821,4,8),(26681,4,9),(26966,4,10),(26884,4,11),(27046,4,12),(14261,5,5),(26756,5,6),(25970,5,7),(26148,5,8),(26384,5,9),(27184,5,10),(27028,5,11),(26986,5,12),(13461,6,6),(27128,6,7),(26853,6,8),(26789,6,9),(27047,6,10),(27040,6,11),(27032,6,12),(0x5cd47,6,21),(0xc78d2,6,22),(0x10de9c,6,29),(0x6f685,6,35),(0x458ae,6,45),(0x3d65b,6,46),(0xc9bf4,6,51),(0x2161d2,6,53),(13320,7,7),(27524,7,8),(28534,7,9),(27507,7,10),(27487,7,11),(26983,7,12),(13583,8,8),(27331,8,9),(27128,8,10),(27167,8,11),(27042,8,12),(13273,9,9),(26580,9,10),(26777,9,11),(27012,9,12),(13458,10,10),(26616,10,11),(27051,10,12),(0x10645e,10,36),(13539,11,11),(27039,11,12),(13486,12,12),(0xde19f,12,18),(0x4f4c1,12,22),(0xd7eba,12,25),(0x4ad31,12,33),(47545,14,29),(3161,14,39),(0x61187,14,50),(71709,14,51),(0x80220,17,53),(0x312aa,18,49),(0x7ffc6,18,53),(0x4251d,20,50),(0x25888,21,29),(0x35e31,21,36),(2059,21,39),(0x3c98f,21,52),(0x85806,22,36),(0x2f5eb,22,46),(0x35f62,22,49),(70427,22,50),(0x34018,23,46),(0x363c7,23,49),(0x48066,23,52),(0x2636b,24,50),(93064,25,49),(0x551c7,25,53),(83942,26,46),(68688,29,32),(0x46d9d,29,33),(0x4e8ad,29,45),(9551,29,50),(0x6c60d,29,53),(0x2edc6,31,50),(0xeadff,32,36),(18999,32,39),(0x21147,32,46),(46861,32,47),(0x19150,32,51),(43986,32,53),(77045,33,36),(2311,33,39),(0x6d36e,33,46),(0x74eb0,33,50),(0xf3c90,35,36),(20877,36,45),(3356,36,49),(0x8bbbf,36,53),(6960,39,45),(0x3c79e,45,46),(0x3dbb6,45,49),(0x6e1e9,45,52),(0xb194a,46,52),(0x1862b0,46,53),(0x51b50,47,50),(0xbb927,48,50),(0x5ce95,49,53),(0x252c1f,50,53),(0x9a556,51,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(7433,![1,3,0,-1,1,3,-1,-4,-3,-2,-4,3,0]),(373,![2,7,-2,40,11,-16,-13,14,-15,-19,2,-1,0]),(45,![40,-13,-28,8,-1,36,-7,-5,-7,-3,20,-20,0]),(1181,![17,6,-20,-5,18,40,1,-29,-19,-20,-3,1,0]),(1461,![5,-12,-23,36,-7,12,0,40,8,-31,-23,-16,0]),(790,![12,32,22,40,14,-17,4,-11,-9,-11,13,-11,0])]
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
theorem conclusion : AffineWireTree.Solves t8436 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8436

namespace W113Vega13.C00.N8438
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8438
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8438.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x1d314149227a7a5c,0x110101021100,[.raw 2 0x35ddf5f 27 0x1360205330a320f3105300a2d1424061d061a0219021604132317]⟩,⟨2,0x5640a882fa20156,0x110121001110,[.raw 2 0x35ddf57 27 0xa3614350a330532053101270a240a21021f081802142317012d02]⟩,⟨2,0x10d1483f45d87388,0x1001010201110,[.raw 2 0x1f77f57 27 0x12f020c040f3505320a2e192d1e2402210a20081d041506122315]⟩,⟨2,0x16d069d3cb350f0a,0x210010000111,[.raw 2 0x3df7fd5 25 0x1300205330f310a2e0a24041d02130411140c14060a031415]⟩,⟨2,0x7b3747bb50c8b9a,0x1010201110,[.raw 2 0x3f77f57 27 0x12f020f3505320a2e192d1e2402210a20081d04150612460c2317]⟩,⟨2,0x14ac4c13d0f7c4f2,0x200100111100,[.raw 2 0x3fdf55f 25 0x12b02233519330a31012801270e1d0a160e0e060d780c6e15]⟩,⟨2,0x9b59e2b22ece2a2,0x1010010200110,[.raw 2 0x1df7fd7 23 0x132020533052f0a2b0221061c021b0219021706121e13]⟩,⟨2,0x195488c08da71488,0x110101020111,[.raw 2 0x35ddfd5 29 0x53605320530052d142406210220061d02190213020e1e021e19013102]⟩,⟨2,0x58bdf00b5207390,0x110121000111,[.raw 2 0x35ddfd5 24 0x37363730032a6e2408211e1f1e1b1e19080f01cd13013102]⟩,⟨2,0xcfa2c350d4e7918,0x1010121000,[.raw 2 0x3f7777f 21 0x134020532052d0a240421021d0211020e0a0c0a11]⟩,⟨2,0x125d7d7a362395fe,0x1001010121000,[.raw 2 0x1f7777f 29 0x13102053605320530052d142406210220061d02190213020e1e021e19]⟩,⟨2,0x3b7ea17572004a2,0x1001020110001,[.raw 2 0x1f7f5fd 27 0x12d020a3614350a330532053101270a240a21021f081802142317]⟩,⟨2,0xb6e069ca12000fc,0x1120111000,[.raw 2 0x3f5f57f 34 0x28e343733372e192b012901dc240a1f361d36182017201402de170135020c020206]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8438.length) := [(0x1d475d03fdc590528,0,49),(0x52aecfe874180780,2,29),(0x4953e4a655b4848,2,39),(0x13c0377dda060212,3,45),(0x1bbb76b99e1805286,3,48),(0x7c45a3a98088a164,12,17),(0xb52ba4cddfe44318,12,26),(0x310e19d7e817a4f8,12,32),(0xed6f912098fd6590,12,33),(0x6ed857b1ad1156e,12,42),(0x318419bfefb58528,13,51),(0xbe6cdb83fc0cac0,14,14),(0x1cd306044e79637c,14,20),(0x61e8695da6da0de,14,29),(0x6d6c09256870fe,14,39),(0x4a65c4dfa7441a1e,14,46),(0x34081a3c3645885a,14,50),(0x1bed9f0c7809889a,17,29),(0x119be43a5b3fdda2,17,50),(0x1eda7e8da5f4ffd0,18,18),(0x6499c5bb9ec0318,18,25),(0x2985a9fd94aa81ac,18,50),(0x1da44b2778a87710,19,47),(0x14cbc9572d23d3ec,20,24),(0x131d32ceeaeaff8a,20,54),(0x1fdf671fac12f04,21,21),(0x2482b6e5104a397c,21,29),(0x316cd28e4479d66c,21,36),(0x204a1735adc9fce,21,39),(0x292c56cb03bafb74,21,46),(0x491dfc2119ef93e8,22,36),(0x3c2d237f178787a,22,45),(0x5afce1324cbd918,22,50),(0x6d77d4ea85951bc0,22,53),(0x9718a1a9caba8c4,23,23),(0x124f5d1a01ed1f78,23,36),(0x19189890c05a7984,23,45),(0x14612b5b366cc94c,23,49),(0x829db793d863cba,23,50),(0x3931344c51381ada,23,52),(0x4d8e62e5698ddf82,23,53),(0x3c048b2e7b15066,24,29),(0x74b1de50a180dcc4,24,46),(0x13a83f647fc141dc,24,49),(0xdd092dc1ad83670,24,51),(0xe7b141db610f5ec,24,52),(0xedaa445255f5e76,25,29),(0x38e91b0175521d0,26,51),(0x9e920689d3998be,27,29),(0x161450a87251b068,28,36),(0x14fc53505970cbc2,29,29),(0x2c60b419f47b6c,29,42),(0x188b149c0cae6c6b,29,43),(0xf2d529b0979cfba,29,50),(0x2084e048145f48c1,29,54),(0x435546d0b126592e,32,46),(0x1ff1e5102e401a88,33,33),(0x9ec06fe962a4d74,33,36),(0xb45b136dffcccf32,33,46),(0x2c73ba5d8ea13330,33,50),(0x550e45d3c58065e,36,38),(0xc9b7f60646c1bf6,36,39),(0x251bd0b4c7827d2,39,54),(0x51bb14bc87b219a,40,46),(0x59cfcf3e35f595c,40,54),(0x5a011f11b8cf808,42,46),(0x3a4de02bf4ecd3a,42,54),(0xc8a72bc60dd3ba1b,43,47),(0x29c904a807870fe,43,51),(0x927d98fa8267d727,45,46),(0x1f75f58cd6eb3000,46,46),(0x298c55309582cc35,46,54),(0x1ee4eb588a4d3114,47,47),(0xce929f07769de396,47,50),(0x10925d209cc1770,47,51),(0x5e4f2cae7a9fb377,48,51),(0x2f152def03724ac5,51,51),(0x51e4213a01bd1577,53,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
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
theorem conclusion : AffineWireTree.Solves t8438 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8438

namespace W113Vega13.C00.N8439
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8439
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8439.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x27819627b24a92ece,0x1001010121000,[.raw 2 0x1f7777f 25 0x131020532052d052b142406210220061d0219040e14021915]⟩,⟨2,0xfae7263a222d711,0x100101211100,[.raw 2 0x37ddd5f 10 0x12b0206040136020a04]⟩,⟨2,0xf10cf6014b7d89bc,0x200100111100,[.raw 2 0x3fdf55f 25 0x12b02233519330a31012801270e1d0a160e0e060d780c6e15]⟩,⟨2,0x12a0c4f0760357b8e,0x1001010200111,[.raw 2 0x1f77fd5 27 0x136020204053505320a31052e0a240420041d02120a060a030f15]⟩,⟨2,0x26cc96a875f744963,0x210010000111,[.raw 2 0x3df7fd5 25 0x1300205330f310a2e0a24041d02130411140c14060a031415]⟩,⟨2,0x1606d915cc937319d,0x110101020111,[.raw 2 0x35ddfd5 25 0x532052d052b142406210220061d0219040e14021915013102]⟩,⟨2,0x9307117452b3a8f9,0x110121000111,[.raw 2 0x35ddfd5 25 0x2330012a01265a240a2104200e1f121b0e19040e7315013102]⟩,⟨2,0x6a8d872b6252111c,0x110101211100,[.raw 2 0x35ddd5f 22 0x12a012901280127012614214620141a01af11013602]⟩,⟨2,0x32a4a7ebf4fcf288,0x1120111100,[.raw 2 0x3f5f55f 31 0x5a34052f052e142b022a14241c21041d0a1b2a180217081578190135020c04]⟩,⟨2,0xee53efa2363325c4,0x1001120111100,[.raw 2 0x1f5f55f 22 0x12a01290128012701261421141a461801af11013502]⟩,⟨2,0x366142556901b60f,0x1001010200011,[.raw 2 0x1f77ff5 22 0x13602012a012901280127012614214620141a01af11]⟩,⟨2,0xa2def2f12e27f099,0x1011010200011,[.raw 2 0x1d77ff5 10 0x136020a04012b020604]⟩,⟨2,0x37e0cd0d796a54f2,0x110101210001,[.raw 2 0x35dddfd 27 0xf3505320a2e192d1e2402210a20081d041506122315012f020c04]⟩,⟨2,0xa07b528dd2a49b41,0x101101211001,[.raw 2 0x375dd7d 23 0x533052f0a2b0221061c021b0219021706121e13013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8439.length) := [(0x224d7d6818a6dfa43a,0,49),(0x4b3a88a5e3fff2958,2,29),(0x7a5183da007c020c,2,39),(0x15084dc0919240d522,2,47),(0x7856419b4470c63b7,2,54),(0x19e2ae677851ad724,3,32),(0x11f99ae2cf4156a1be,3,33),(0x29588d46efbf2419ef,3,45),(0xa98f339c524ca981f,3,48),(0x5622dc5b918381559,3,50),(0xcfdb0f8be4d732b01,3,53),(0x13212019b35c9d06de,6,6),(0x486401bacfcf1876,6,21),(0x1c4355dc10f33b8b8,6,23),(0x73fbe9923fcd16c8a,6,32),(0x95cade3e49b8a3451,6,46),(0x45d55ef72ce074378,12,14),(0x1336e9300c483a5f90,12,17),(0x69d6400d2fed275d8,12,21),(0x472a14a27da8b3e22,12,22),(0x7e7f098faa0da1240,12,24),(0x4d5700f4e7eb4d4fa,12,26),(0x72c9c2320f601c2c8,12,28),(0x218e88e326e0b877ac,12,33),(0xcccf3fa79091893,12,38),(0xba8a44c80ae626f,12,42),(0xc0f4e1d8c2e69be,14,20),(0x1139f0df892e06658,14,36),(0x5cfe290a27a98cf,14,39),(0x27779fb808515a307,14,50),(0x48114d67d3f8d9695,14,53),(0x9c73784479858d1a,14,54),(0x24a7393eaf5f222f2,17,29),(0x1b060fe3090f75856,17,46),(0x222bab0812c8e6641,17,54),(0x3d727343f82be5b70,21,29),(0x5be46ae8b3b0499ba,21,36),(0x1eb9cac5ec734d7d3,21,46),(0x4e78c8aa5c36f5a6,22,29),(0x2b8405187dbd5c654,22,36),(0x4f4ef93b3b74d1970,22,50),(0xb0ae338931bb182,22,51),(0x8ad28b1d1bc329411,22,53),(0x50b9471e5a9452e32,22,54),(0x575aec8c3501a44dc,23,49),(0xf8bd6696ea3efb36,23,52),(0x5c33ec787e1a8b1a4,24,46),(0x27a4035ae7f980b73,24,47),(0xcb3d2ca306c45d31,24,49),(0x89adb1f49371169e4,24,50),(0x480524fed73b12c4,25,46),(0x13ceccf625b6ab186,29,29),(0x3fe6ee130cf6b6190,29,33),(0x2966fda88edf54ca,29,35),(0x82a8406f214426648,29,45),(0x3aa7e73dc517e373b,29,46),(0x8394016f20c3dba8,29,54),(0x4e437a258dabecc0b,32,46),(0x3a6e8abcdaec216d,33,33),(0x7374d7b785e651d72,33,36),(0x1c121e268c6f4a65,33,39),(0x6b456dd5758e9be9f,33,46),(0x3053bcb1af74b7eec,33,47),(0xc30f00038f5b218c,33,50),(0x1a668212a13a62a25,33,53),(0x7fb6ba3d8a2049c4,33,54),(0x1e62a17df40e0d505,36,46),(0x5253c0cf3bc92de3,38,46),(0xde8f0bddf8ed60b,39,46),(0x249c77774f196ac03,46,50)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x208647d05b2575a5,![2,2,-2,-3,0,-3,2,-4,2,1,4,4,0]),(0xc0a5281ab264f626,![0,2,1,0,1,2,-1,-4,-3,0,-2,1,0]),(0x6880ed26eef30da9,![3,4,1,1,-2,-3,-2,1,-2,-1,4,0,0]),(0xf1b9f2854d05702d,![4,-1,-2,1,-1,2,-1,-1,-1,-2,-1,1,0]),(0x9bfd6ffd626f33d0,![2,-3,-3,-1,-3,-1,-1,4,1,-1,1,1,0])]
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
theorem conclusion : AffineWireTree.Solves t8439 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8439

namespace W113Vega13.C00.N8441
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8441
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8441.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 6 → CachedRows.Data := ![⟨2,0x4280e,0x210010000111,[.raw 2 0x3df7fd5 27 0x130020534053305320f31052e0a24041d021204110a060a030f17]⟩,⟨2,0x1ea3c,0x200100111100,[.raw 2 0x3fdf55f 10 0x12b0201340131012c06]⟩,⟨2,0x3ee12,0x1001010121000,[.raw 2 0x1f7777f 19 0x131020534053002210220021d021902180a0f]⟩,⟨2,0x355ee,0x110101020111,[.raw 2 0x35ddfd5 19 0x534053002210220021d021902180a0f013102]⟩,⟨2,60599,0x1010010200110,[.raw 2 0x1df7fd7 23 0x132020533052f0a2b0221061c021b0219021706121e13]⟩,⟨2,65343,0x1011020001111,[.raw 2 0x1d7ff55 25 0x1350219330a320f310a2d32240a20041d02180211020e1415]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8441.length) := [(24637,0,0),(50177,0,1),(50869,0,2),(49478,0,3),(50036,0,4),(49682,0,5),(49877,0,6),(49591,0,7),(50177,0,8),(50839,0,9),(49473,0,10),(50383,0,11),(50411,0,12),(0x53771b,0,49),(24986,1,1),(49842,1,2),(50121,1,3),(50031,1,4),(50113,1,5),(50072,1,6),(50106,1,7),(50008,1,8),(49864,1,9),(50126,1,10),(49974,1,11),(49936,1,12),(24513,2,2),(0x1b7ef3,2,3),(50046,2,4),(50416,2,5),(50183,2,6),(50535,2,7),(49848,2,8),(49065,2,9),(50653,2,10),(49619,2,11),(49575,2,12),(0x1e838b,2,29),(22116,2,39),(0x40d1b2,2,46),(0x1f2325,2,49),(0x30a7dd,2,50),(0x658ed,2,51),(24844,3,3),(50018,3,4),(49788,3,5),(49915,3,6),(49725,3,7),(50120,3,8),(50583,3,9),(49631,3,10),(50257,3,11),(50307,3,12),(0x1c3811,3,32),(0x112797,3,35),(0x1cc511,3,48),(0x14678d,3,52),(25013,4,4),(50021,4,5),(50023,4,6),(50022,4,7),(50018,4,8),(50024,4,9),(50033,4,10),(50025,4,11),(50022,4,12),(24927,5,5),(49948,5,6),(49819,5,7),(50086,5,8),(50409,5,9),(49778,5,10),(50180,5,11),(50203,5,12),(25004,6,6),(49923,6,7),(50066,6,8),(50190,6,9),(49932,6,10),(50110,6,11),(50089,6,12),(0x14b78a,6,36),(0x1c0053,6,43),(0xed6a2,6,47),(0x1aeebb,6,49),(0x1fc560,6,52),(0x508b2,6,53),(24892,7,7),(50110,7,8),(50475,7,9),(49703,7,10),(50217,7,11),(50232,7,12),(24999,8,8),(49859,8,9),(50156,8,10),(49958,8,11),(49950,8,12),(24564,9,9),(50640,9,10),(49652,9,11),(49589,9,12),(24800,10,10),(50292,10,11),(50307,10,12),(24936,11,11),(49845,11,12),(24908,12,12),(0x908fb,14,36),(3540,14,47),(0x2c16a,14,50),(0x233e0,14,53),(92549,17,47),(0x7143a,17,52),(0x53dfc,18,35),(91041,18,52),(0x32e5a,21,29),(83981,21,46),(0x8766c,21,50),(0x5dd2f,21,51),(13196,22,32),(0x9b541,22,52),(0x2716b,24,46),(0x6bfab,24,50),(70449,24,51),(18050,25,32),(0x3c9b6,25,35),(952,25,46),(34540,25,52),(0x2723a,27,50),(0x24f51,29,29),(59727,29,32),(0x2ddeb,29,33),(0xc4251,29,35),(0x18e88,29,43),(0x34f41,29,45),(0x57a96,29,46),(0x1cc05,29,48),(0xa13d9,29,52),(0x24777,31,50),(0x23083,31,53),(0x190b4,32,46),(0x5ce19,32,47),(66853,32,51),(0x61eea,32,52),(0xc199f,33,50),(0x775ed,33,52),(0x3b69a,33,53),(0x117d86,35,36),(0x3bbbb,35,52),(0x67283,36,45),(0x14f5a0,36,46),(84841,36,48),(0x858b7,36,51),(0x1e4a23,36,53),(20913,39,45),(0x6ef4b,43,46),(0x823c7,43,50),(0x99b00,45,46),(0xc26b5,45,49),(90699,45,51),(0x54cd7,46,48),(0xaad42,46,50),(0x9449a,47,49),(0x8293f,48,50),(0x102f6d,48,51),(0x57a30,48,53),(0xa25ef,49,52),(0xec997,49,53),(0xa7c89,50,50),(0xb7af2,50,53),(0x18230c,51,53),(0x45a3d,52,52)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(69056,![2,3,0,1,2,2,-1,-4,-3,-3,-3,2,1]),(1306,![35,-7,-40,24,0,16,7,20,-7,-38,26,-16,-18])]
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
theorem conclusion : AffineWireTree.Solves t8441 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8441

namespace W113Vega13.C00.N8443
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8443
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8443.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x17bece476b70,0x110101020111,[.raw 2 0x35ddfd5 27 0x233505341e3205301e2d012a32210e1d0e1802150c0e6417013102]⟩,⟨2,0xc7e5561fccc,0x110101021110,[.raw 2 0x35ddf57 21 0x53605330532053104210220021d02180a11012d02]⟩,⟨2,0x366ed2df65b6,0x110121000111,[.raw 2 0x35ddfd5 29 0x2d352d345f30022601be241221361f481b24191215100f02ed17013102]⟩,⟨2,0x76b7828063e,0x1210010001111,[.raw 2 0x1df7f55 27 0x134013101300203080a3505330531052e041d0218021502110f11]⟩,⟨2,0x4cd60342530,0x210010001111,[.raw 2 0x3df7f55 25 0x1300203040a350f3405331431052e041d0218021502110f13]⟩,⟨2,0x5fca2805aee,0x1001010201110,[.raw 2 0x1f77f57 14 0x1340131012f060135020a020006]⟩,⟨2,0x5322a3ac1ac,0x1210010000111,[.raw 2 0x1df7fd5 36 0x134013101300623362d3541335a314b2f142e01273020041f301d121808172e1201e11b]⟩,⟨2,0x44a83d90c472,0x1001010121000,[.raw 2 0x1f7777f 27 0x13102233505341e3205301e2d012a32210e1d0e1802150c0e6417]⟩,⟨2,0x171fc8ded3be,0x200100111100,[.raw 2 0x3fdf55f 10 0x12b0201340131012c06]⟩,⟨2,0xa3e0d7eccc0,0x1011010200110,[.raw 2 0x1d77fd7 12 0x13202090401350203020006]⟩,⟨2,0x2b6fc63bf6e6,0x1011010200111,[.raw 2 0x1d77fd5 37 0x373401a532373001a52d092a2c205a1d2e1a2c18019c161815020f160e04e71b0135020304]⟩,⟨2,0x27e366ef1202,0x100101211000,[.raw 2 0x37ddd7f 37 0x135020304373401a532373001a52d092a2c205a1d2e1a2c18019c161815020f160e04e71b]⟩,⟨2,0x6853a8c7e2,0x100101211001,[.raw 2 0x37ddd7d 12 0x13502030200060132020904]⟩,⟨2,0xddcac26f5c6,0x1001010120001,[.raw 2 0x1f777fd 21 0x12d02053605330532053104210220021d02180a11]⟩,⟨2,0x20090bdc0b8e,0x1000120111100,[.raw 2 0x1fdf55f 10 0x1310224020206012c02]⟩,⟨2,0x8b09271271c,0x201101111000,[.raw 2 0x3f5d57f 36 0x23362d3541335a314b2f142e01273020041f301d121808172e1201e11b01340131013006]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8443.length) := [(0x2ad9b83aee0c4,2,29),(0xde4bfb331a46,2,50),(0x1966eb82ef270,12,33),(0x2c5327bb84c,14,22),(0x1f10b1fa8ec,14,29),(0x230611853a9c0,14,36),(0x4c6ac8b7c24c,14,45),(0xefb9ef249b92,14,49),(0x104787727422e,14,51),(0x110c33cf5c9e8,14,54),(0x19d446f68e8c,17,29),(0x191dd0c42618,17,43),(0x8a476a5702d8,17,45),(0x8be4689e52e0,17,47),(0x21d8567c82e2,17,50),(0x99481d210648,17,52),(0x67e6c7f28a44,17,53),(0x241085633d5a,17,54),(0x45587ae93bdc,18,33),(0x1ee7846230d8,18,45),(0x16c02bd27b78,18,48),(0xda20c00c450,20,21),(0x57a2335653d4,21,29),(0x16148f45a24,21,47),(0xfc24ff51a6,21,49),(0x86503fb39780,21,50),(0x1f6c385a306c,22,22),(0x17e36241f2a8,22,29),(0x40a7a61038c,22,33),(0x57f0753b2992,22,45),(0x10d13d9c20e16,22,48),(0x7fbf9acbeae2,22,50),(0x24d9436b973e,22,52),(0x148038eb6f8c,23,23),(0xf4e666abc0c,23,31),(0x3b9a017d1e0,23,40),(0x34994a54df4,23,46),(0x52b3eb018abe,23,49),(0x231aede5743c,24,24),(0x57508e7c38d8,24,36),(0x854ca5f5ca90,24,46),(0x200b2d10ba28,24,47),(0x7207c555c46,24,49),(0xaaa97d3f4090,24,50),(0x2c6d7f98968,24,51),(0x7b4e952c34e,24,53),(0x6c4f9eeb161c,24,54),(0x2ff6f9a748ea,25,46),(0xb1c21008f0b4,26,49),(0x799e1fe473b6,26,54),(0x1afed5d2e8aa,27,46),(0x28284d9c21e,27,54),(0x31064a6c6604,29,29),(0x350af1d928ec,29,33),(0x20247caa6ae8,29,45),(0xfe37fc4e13c,29,46),(0xd862d1191ce,29,52),(0x3cb317f7e264,31,46),(0xa76243a8fc6c,32,36),(0x1b5e1af5e676,32,47),(0x55b2a0340e7e,32,51),(0x82cbe2e3ccc8,32,54),(0x275edd6a4d58,33,33),(0x991939e866b0,33,46),(0x62256b762472,33,48),(0xc54e6a439bde,33,49),(0x10fc82cf26610,33,50),(0x972126c0d53a,33,54),(0x1318b021e6da,38,46),(0x83ed785e986,42,54),(0x169925413c08f,45,49),(0x4a14eb89a5f9,45,54),(0x84093ea6c99b,46,53),(0x74a4846f16,48,54),(0x3b2aaf89d469,49,52)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 71
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t8443 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8443

namespace W113Vega13.C00.N8444
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8444
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8444.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x12a86ea48bc41659289c6b573f33f2,0x1210010000111,[.raw 2 0x1df7fd5 36 0x134013101300637351e334b31322f1e2e01271420081f2a1d0c1712121611460301b91b]⟩,⟨2,0x934c27d8c6700ff1f1786c87e99da,0x110020000111,[.raw 2 0x35fffd5 29 0x1300202de310b27042602de242821461d281946186e1703f40604f115]⟩,⟨2,0xb1c89d8ac2587db7964c22eefc698e,0x1001010121000,[.raw 2 0x1f7777f 25 0x1310205361e3505341e32192d012a2e210c1d0c180c0e5a15]⟩,⟨2,0x55b86178671880e63db66eff329752,0x110101020111,[.raw 2 0x35ddfd5 25 0x5361e3505341e32192d012a2e210c1d0c180c0e5a15013102]⟩,⟨2,0x6105513c6c7ce6a947100cfe6138a0,0x110121000111,[.raw 2 0x35ddfd5 29 0x2d352d345f30022601be241221361f481b24191215100f02ed17013102]⟩,⟨2,0x6318d26cbd92a1645b211eb451e840,0x200100111100,[.raw 2 0x3fdf55f 10 0x12b0201340131012c06]⟩,⟨2,0x28e94bdfff2b9b659f8cc319c1d96,0x110120000111,[.raw 2 0x35dffd5 41 0x32344b330f8530322e0e2a01280cf224018c1f02c01d02ca181416018c140182120fb71b0131020604]⟩,⟨2,0x344a3baf65ed87688f22a80f366818,0x1011010200111,[.raw 2 0x1d77fd5 37 0x373401a532373001a52d092a2c205a1d2e1a2c18019c161815020f160e04e71b0135020304]⟩,⟨2,0x3512e8a3ee6170ff88696a52ad83f8,0x211010000111,[.raw 2 0x3d77fd5 35 0x5360a330a311e30052f0f2e052b02210c1d081806160c0e3219013501340131020308]⟩,⟨2,0x3607b3376b40fff86ab827a39e01c,0x1211010000111,[.raw 2 0x1d77fd5 27 0x1434053319310f30052e052b061d04180416060e19150135020304]⟩,⟨2,0x156f597d7e1a75fa182f8bbd25f8d4,0x200101111000,[.raw 2 0x3fdd57f 27 0x1350203041434053319310f30052e052b061d04180416060e1915]⟩,⟨2,0x3d82a9140503e34895d54aa4e3767e,0x1001010200111,[.raw 2 0x1f77fd5 14 0x134012f012d060135020a020306]⟩,⟨2,0x3ac2d753b32537d90e45316ed5d078,0x201101111000,[.raw 2 0x3f5d57f 36 0x37351e334b31322f1e2e01271420081f2a1d0c1712121611460301b91b01340131013006]⟩,⟨2,0x119119ffa53a0f917f50f7f6e0eca,0x1200101111000,[.raw 2 0x1fdd57f 35 0x1350134013102030805360a330a311e30052f0f2e052b02210c1d081806160c0e3219]⟩,⟨2,0x80702a4f8417af4b8455edf51068,0x100101210000,[.raw 2 0x37dddff 22 0x13502012a01290128012701261421141a461601af11]⟩,⟨2,0x164685bf37ab8f145a5bbbe7a163b2,0x110101210001,[.raw 2 0x35dddfd 14 0x135020a02000601340131012f06]⟩,⟨2,0x21032a534e3fa68a66753433ee5d9e,0x101101210001,[.raw 2 0x375ddfd 27 0x1e360f35052f012a06210220061d021b0c12041137150132020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8444.length) := [(0x38528077c18acebe24eb0086071082,2,39),(0x3729e2f86585153adcef31cc704cbc4,2,50),(0x13b4a359446cc157f22a88dfec3dc9c,3,15),(0x74d0a78445355cfe93e13510213bc68,3,33),(0x3c85239b8b0e1488f6fa7ec14d27106,3,45),(0x9322660bef111871973d03e2bb50fd2,3,54),(0xd7e6f6477318d703861a64876fe88,6,46),(0x1b950742f339c6515c52a5a6c6c4c74,10,51),(0x861fc341499572ba3a79e30f15da08,12,17),(0xa7cdf53d03703794ee7bf5fc7bc664,13,52),(0x3fe368b2de7e536dbf5efb162b1a74,14,29),(0x29adff421a7266c3ea7a37b2d9e0030,14,36),(0x5ae07daca588a42aacf10457f223f6,14,48),(0x11228260c33b27147fffe515caa0056,14,49),(0x217d653e602fe2e9fcecf6da12e3a,14,50),(0xceae0eaf2cfd81739b4799212c5aa4,14,51),(0xb7c87d56c5798aed12d9a380bbab38,17,29),(0x4793ec4fe00635d490501f23c7594,17,36),(0x7c0bfbd5a3ce4d99323a2b97cf491e,17,47),(0xcfe2af58aff08cc6d9a2bdaddd0432,17,50),(0x2d91b4c2ffb1653a46fd58d330a1fe,17,53),(0x19b5db09a11320b019ab034ce141f4,18,23),(0x12b87b474c22b51d0218fcd724140,18,49),(0x9078ac80ea0fc7ef7fe763b8100408,18,52),(0xf3277ee9eb1e26ddab8414beeaebec,21,29),(0x12bbb8867fa247ff6ea79163e594a18,21,36),(0x7187bf1ba09dc53a26f17fbcd6a00e,21,49),(0x13d3acec127d2ce880d5420297fb20,21,51),(0x28b95095bc1ab6678c6606f1d4026b2,22,50),(0xf9d1c8f023106773d0480bc7539bb4,22,51),(0x6dc8734385be3f702a2cf642575a92,23,46),(0x1db8a431d517154507426dda5029232,23,49),(0x795cd765858c2ba6e87b8b5fe827c,24,39),(0x1110840facd21144be56c47272c63e8,24,46),(0x5b7ac39c520ab1b59cea5e0171d47e,24,49),(0x17add3a9f1c087b6281f1dbbb9bb12c,24,50),(0x1f3ee5113df340ab3a8ad4160a7582,24,51),(0xb345041d1d0d5ebb799df182aa8f18,24,53),(0x535ae1469bcbda2fa25224f738ba50,25,46),(0xd9af0ebefeeeadf93f82509f845b0,26,52),(0x1a591f22def1430ecb98917ea00440,27,29),(0xa33633838182b0650c7db83087fa4,29,29),(0x2b921181e42d448f00f390d600b780,29,32),(0x13828b0033a0b4dbab2f2840b910088,29,33),(0x3af14ea15d99f5265ff1d30034e60,29,42),(0x353a91727b1449d40c861be125962a,29,52),(0x4a70d644fa5b7f8e3be4f6841bd3fe,29,53),(0x2229291c2596e8f72232b350b532a10,29,54),(0xef8c86c63628708c04bf2a4860512,31,46),(0x17b9b733c0ac5cd0cf8d4e63ed44608,32,36),(0x112932d81ec96bfcf933c006a7868c2,32,46),(0xb0200a8476caf905343f4804962b2,32,47),(0x1708c9c233d6bd26297e6dfd216e46,32,51),(0x34c054abe40447bbdb413fa630591a,32,53),(0x138de144a2bd1f4b1a7cd83ffa822b8,33,46),(0x384fe7cdf62891676290bba40817812,33,49),(0x25e7950b15a6d30692ce2ea8cdafdcc,33,50),(0x7e5d5aa87dcc7a00821b2f9a1cd378,33,51),(0x334e7f9ba8f949f91294d2a5540940c,33,52),(0x1784f8877e475dee2421bddab3b3fa,33,53),(0x5dbda51f7988802f532f76da32a40,38,46),(0x16bbaa587e8adf87b4ec4c4131161a,38,52),(0x877a72a3076f665b0e212395c8cc7,40,52),(0x1cff766b543206307bea05a6a22377f,45,49),(0x1681577ed2c0db5c9593a6eb96bb757,46,53),(0x3966a21b956fa56df3ae72f6c63db29,49,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0xfa85dc807699755cb08b7652b58,![3,18,9,1,6,34,14,-40,-18,2,-17,-6,1]),(0x88216403164b4c27404cb0983280,![15,25,8,6,-4,-10,-40,-3,-30,9,18,5,2]),(0x4a591d9a59ed7849d6ecc3cec214,![18,18,-10,3,10,-21,23,5,-4,7,-7,-5,40]),(0x5042f6b3cf0a8b7f2a21bbc26cd284,![1,1,2,0,3,1,-1,-4,-1,-1,-4,1,0]),(0x3be5576b6308c3baf403def65e478c,![2,0,-1,4,0,-1,2,0,0,0,-2,1,1]),(0xc6ab8ac5c659727a4266808cbfd8,![40,-8,-21,0,-5,27,-4,-5,-13,-16,12,-5,-1]),(0x5596dbd36a160f4661978dee9704,![22,13,-3,17,-23,-40,-40,29,-1,10,28,10,25])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 144
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t8444 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8444

namespace W113Vega13.C00.N8448
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8448
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8448.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x201e1726eb0b06921b6,0x110101021100,[.raw 2 0x35ddf5f 8 0x13402012d020104]⟩,⟨2,0x39f7494500e5108c1c2,0x200100111100,[.raw 2 0x3fdf55f 19 0x12b020a350531021d02140212040e0a0c0f0f]⟩,⟨2,0x4679a33e0cb0f40a8,0x1001010120001,[.raw 2 0x1f777fd 8 0x12d020134020104]⟩,⟨2,0x89cdbaedb149c4fbe8,0x1001020110001,[.raw 2 0x1f7f5fd 27 0x12d0214350a340a310a2f01271e240821021f021d0618040e2317]⟩,⟨2,0x22c28fd9ceadb1e9baa,0x1001010201110,[.raw 2 0x1f77f57 29 0x12f020c040f350f2e192d1e2402210a20081d0219041504120a0c2317]⟩,⟨2,0x195ff7c616208d7b5be,0x110101020111,[.raw 2 0x35ddfd5 21 0x5300a2402210220041d02190a0c14020f11013102]⟩,⟨2,0x3b4ba80a2e17fbc7c8,0x1110101020111,[.raw 2 0x15ddfd5 21 0x5300a2402210220041d0219280c14020f11013302]⟩,⟨2,0xb0442ee56037db107e,0x110121000111,[.raw 2 0x35ddfd5 24 0x37343730032a6e2408211e1f1e1b1e19080f01cd13013102]⟩,⟨2,0x163a1ee7217a8b65c48,0x1010121000,[.raw 2 0x3f7777f 21 0x1330205300a2402210220041d0219280c14020f11]⟩,⟨2,0xbb4149b0256edd3f42,0x1020101110,[.raw 2 0x3f7f757 25 0x12f0205351e3405311e2d01286e24021d0c0e080d0a0c3715]⟩,⟨2,0x9602b47b9f7541ad64,0x210010000111,[.raw 2 0x3df7fd5 25 0x1300205350a31052f052e0a24041d02120411140c0a060f15]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8448.length) := [(0xf17dee296bde22c0e60,12,14),(0x32d83338904d817b004,12,18),(0x13a7d891dec1788c73a8,12,26),(0x1ff586ef2c1dfb22274,12,27),(0x4c9794320a66b015ec,12,31),(0x12b2e3959e1263e64464,12,33),(0x2f6a206c7656a48f114,13,50),(0x13b3050edcc87324228,13,53),(0x1a7214d173893b06e48,14,20),(0x1ec5d205a969fa27cac,14,29),(0x2aac2a2037350ddf6c,14,39),(0x8268c7bc35841a94dc,14,46),(0x3891bf628d0dbd222a6,14,53),(0x108692b85823ea74a02,15,50),(0x6330e32e6b87434db4,17,25),(0x20b3ea4615a31a4a728,17,29),(0x128f4b17f9770293310,17,36),(0x42ec5b871602abd381c,17,46),(0x301d99af3024a28efc,18,18),(0x9a99c9a85ae6c088fc,18,32),(0x8e4b5d7548980f21e2,19,43),(0xc2c49fd0f618357e40,20,48),(0x55790a3bf8037b1c80,21,21),(0x9c2ce68b2da005c730,21,23),(0x12a80f83cf7c9fb63ec,21,29),(0x2f45f202047afe1a270,21,36),(0x19aa23a5197ffae830,21,39),(0x745d98d59ac646d9412,21,46),(0x5def5c14475390c182,21,52),(0x11262d16a589bacee82,22,45),(0x1e0ec4f568a124a26a6,22,50),(0x2ad0cf22b1e210100ae,22,51),(0x319cdb194bc9063abdc,22,52),(0x4a8554f12c143b2344c,22,53),(0x3ee5969d5a0c32ae380,23,36),(0x42a55098028c8094360,23,51),(0xfce89646c4dfafed8c,24,29),(0x66fac20ac873557736,24,39),(0x68e9ee0e215c8d11864,24,46),(0x2c27835466244d6eb06,24,53),(0x196fe1a34307805f1c0,25,25),(0x1655e45b115f1cf25a0,25,29),(0x191ab4afa8506ed49e6,25,49),(0x3e110c00c4fd2fb1164,25,51),(0x9b39257af7785969814,26,36),(0x626ada787ea4bcae9c,26,46),(0x114ff1b11d438d0eef4,27,29),(0x8e725ab9c5dd5ebf18c,28,36),(0x1568c5debe257b0a7d0,29,29),(0x1764449eb09445f3f4,29,33),(0x136bb61be16f0019d2,29,39),(0x6ecb8a52c9b0325b18,29,47),(0x3c5198a3e9fb24d4606,29,52),(0x3504cf1e0a7a250197a,31,53),(0x5d108fa987bdf59adee,32,46),(0xdcaf8518f469ed5528,33,33),(0x599217404257dc48f8,33,36),(0xb19dd53600365dad4,33,43),(0xabac293175a568de54a,33,46),(0x11d90898d9a212d45b6,33,53),(0x15cf184487bb152b9b8,36,38),(0x6af3d09293e404a356,36,39),(0x141658f7115d210a85,38,46),(0x1c61fa3c3dfde7824b,39,52),(0x697d6a1898382d46e3,40,45),(0x667e42ff138ea28bc9,40,46),(0x13154025ce941df87e,40,50),(0xaba1457f69cfbbe59d,40,52),(0x17efeee8eee54f6ac4,40,53),(0xada96398d7b4cc951,41,50),(0x108fe99c099d981e47,42,52),(0xba4dc3568b6da1c23,43,43),(0xd1b2547502cff3e8931,43,47),(0xbcae32698b748311852,45,46),(0xb6fd332b0286e31a110,45,49),(0xdd0f4c18a80daad6bad,45,50),(0xbd41eda5dae2d8c45f3,47,48),(0x24cf9c087ec182d200e,48,48),(0x8b174cbaf2d448cc164,49,50),(0xa695e3ae934ff50ecca,50,53),(0x952fb517b782d01f3c3,52,53)]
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
theorem conclusion : AffineWireTree.Solves t8448 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8448

namespace W113Vega13.C00.N8450
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8450
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8450.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0xee0fc3efb3dc8c62646,0x110101021100,[.raw 2 0x35ddf5f 21 0x1340205350a310a300a24021d0419021602130f11]⟩,⟨2,0x27e67f98af061d41983c,0x200100111100,[.raw 2 0x3fdf55f 19 0x12b020a360531052c021d02140212040e140f]⟩,⟨2,0x2fc781d45d6276fbd50,0x1200100111100,[.raw 2 0x1fdf55f 10 0x1360135012b06012c02]⟩,⟨2,0x1c01f510c8640ed9f540,0x1001010201110,[.raw 2 0x1f77f57 29 0x1360135012f060a3605320f2e0f2d14240820061d041902150a001915]⟩,⟨2,0xbac8dc05f94e3bf707e,0x1001010121000,[.raw 2 0x1f7777f 23 0x1310205350a340a300a240221021d0219021502130f13]⟩,⟨2,0x1065ad1fc712acdfda04,0x110101020111,[.raw 2 0x35ddfd5 23 0x5350a340a300a240221021d0219021502130f13013102]⟩,⟨2,0x46e8100431355427ee0,0x110121000111,[.raw 2 0x35ddfd5 24 0x37343730032a6e2408211e1f1e1b1e19080f01cd13013102]⟩,⟨2,0x19d2943af9399879078,0x1020111000,[.raw 2 0x3f7f57f 17 0x133021936012a0a240a210a18020e1e0d]⟩,⟨2,0x1bbd06eca8478de5b0c,0x1001010120001,[.raw 2 0x1f777fd 8 0x12d020134020104]⟩,⟨2,0x7b62ef9f0a4ea9d106e,0x1001020110001,[.raw 2 0x1f7f5fd 23 0x12d020a361e341e2f012732240a1f021d0218080d3713]⟩,⟨2,0x1235a0c301ce37dcb2b8,0x210010000111,[.raw 2 0x3df7fd5 25 0x130020a3605350a31052f052e0a24041d021204110a060f15]⟩,⟨2,0xa2965b497e87eb5e6e4,0x1020101110,[.raw 2 0x3f7f757 23 0x12f020a361e341e2d01286424021d02180a0e080d3713]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8450.length) := [(0xa2b1529d5488893bd94,6,21),(0x4f4259adec46e8fd3fa4,10,23),(0x437ddbfdb47303866544,12,26),(0x2181b7d3472b5acdbb30,12,33),(0x13ccb686b0ee66fd53a4,14,20),(0x1dc00c371a9ba26a2218,14,29),(0x2de73e104d8a04446fe,14,39),(0x14167bcf755eabdf8776,14,46),(0x68c4631a94c367e48bfc,14,54),(0x781b7cd6f73243c3e3e,16,53),(0x66ddd56f86f255be1ec,17,29),(0x81fc0478b12818a7750,18,32),(0x30ab6e75f88900e21e8,18,45),(0x827186d6da7402b1966,18,52),(0x48bc8d21b964842633d2,19,53),(0x23cea22c52dcddff5802,20,48),(0x2d51b79180937b4bbac,21,21),(0xeaa00ecdb01f8d61d4,21,23),(0x3f3a740db4112426c84,21,29),(0x570741b083201b2dc51c,21,36),(0x1827841b42e74fa5502,21,39),(0x2c34960eff4ba15ee948,21,46),(0x37c51d55024d4891436,21,51),(0x162a764f237f31a3ac6c,21,52),(0x139589185ddb3a8c9bb0,22,36),(0x31e54ce498c109976e08,22,45),(0x1080f85537943bda270e,22,50),(0x399aebfb0c9af6b48044,22,52),(0x14fb5d54535f1f5f2272,22,53),(0x235c9577def9f0ffd4de,23,46),(0x2c74423e9e87fdac49b0,23,51),(0xff0f0dc6aae069f71fc,23,54),(0x9e94be8fd4bed46027c,24,29),(0x128f3a8cc474decb774,24,39),(0x11e1a181c64cfa8df026,24,54),(0x1087cc4939c4eaa31b64,25,25),(0xb57fb25db7f0a1d6864,25,29),(0x11cbb696be6245864d50,25,51),(0x6881941d20ab5318d96c,26,36),(0xddbb215c122649f08d2,26,46),(0x15df3857efd3ff3fdf48,26,49),(0x38a99e30e159f914b6fe,26,54),(0x4b9bc59c07110112d60,27,29),(0x381d98ed14f04a54f4b8,28,36),(0x148c56937ef39dc80e34,29,29),(0x4d23b18eae2a6db6b88,29,33),(0x120ac6d229a439c23b2,29,38),(0xdeb451e84fabfb51c8,29,39),(0x252d578d8a50bc8db0c,29,50),(0xd82f751a0a0bdea194c,29,52),(0x2cf411a0c12b6cd2207c,30,53),(0x4d4c4d068be82aa0c108,31,36),(0x11e28cf5229d9db0056c,31,54),(0x5615cae0d559a3b8f026,32,46),(0xdecf7dccd0a56a540e,32,50),(0x86b321ec9067b136c1c,33,33),(0x42be677cf6c906143146,33,46),(0x47a9256b4e18376d663a,33,54),(0xbca0ed2525a84ef9ed4,36,38),(0xd1e39f66eb7fd0eb7ec,36,39),(0x444313b878893b7b0b2,36,40),(0xa1d0ee513393681ffe,36,42),(0x319a7244140f7de0d4e,38,46),(0x210bd00610a8ad1c7be,39,48),(0x16670bc287c49a7bcd7,39,52),(0x325e7b3049d4a05d2c3,39,53),(0x503b1565fe42acb12bc,40,45),(0x206604004e77870dfe3,40,50),(0x24adec985281b663f79,40,51),(0x50e6658ea35b2c7dd6a,40,52),(0x38759db6f6c23b8ec37,40,54),(0x25533495b41a9f934fd,42,51),(0x178e812034b8f977ccb0,43,43),(0x4b6ba6879c2f4f357730,45,46),(0x763879f90ef2dbc534c5,45,50),(0x30497c66733784e13e90,47,47),(0x6f4c0568f83b3a244b58,47,48),(0x23e78061a7852de3be25,48,48),(0x50cf1876a23ae908c8f,49,50),(0x6895abc919e81706263d,50,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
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
theorem conclusion : AffineWireTree.Solves t8450 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8450

namespace W113Vega13.C00.N8452
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8452
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8452.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x421fa74432e8f4c032,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x1674864b89c760745a,0x110101021100,[.raw 2 0x35ddf5f 8 0x13402012d020104]⟩,⟨2,0x797279bacd965db04,0x1001020110001,[.raw 2 0x1f7f5fd 14 0x12d020134012f012c0224020c0a]⟩,⟨2,0x7574118fb9d4dc276,0x1001010120001,[.raw 2 0x1f777fd 8 0x12d020134020104]⟩,⟨2,0x38ef02cf460084ed02,0x1010102110,[.raw 2 0x3f777d7 6 0x12f02013702]⟩,⟨2,0x2f71a0663292333ee,0x1101111200,[.raw 2 0x3f5d57f 10 0x1360206040130020c04]⟩,⟨2,0x54a01e23e6fe4f918,0x1001101111200,[.raw 2 0x1f5d57f 8 0x135020604013002]⟩,⟨2,0x6189504faf8ec314a,0x2100111100,[.raw 2 0x3fdf55f 8 0x13602012c020c04]⟩,⟨2,0x15a9585f646329a8fe,0x110121000111,[.raw 2 0x35ddfd5 24 0x37343730032a6e2408211e1f1e1b1e19080f01cd13013102]⟩,⟨2,0x11dca313c7d815c4e0,0x110101020111,[.raw 2 0x35ddfd5 23 0x5350a340a300a240221021d0219021502130f13013102]⟩,⟨2,0xb6793c0d6ff3726dc,0x110100201100,[.raw 2 0x35dff5f 22 0x12e02012a01290128012701261421141a461901af11]⟩,⟨2,0x59c6af51d4d250a82,0x110121001110,[.raw 2 0x35ddf57 14 0x134012f012c0224020c0a012d02]⟩,⟨2,0x7db1902afc3df4b22,0x110020000111,[.raw 2 0x35fffd5 30 0x1300201e13401e13101290e2701c8240a21281d5a193218018c1704bf15]⟩,⟨2,0x10a0ae7309b526d4b4,0x110010000211,[.raw 2 0x35f7ff5 8 0x130020135020604]⟩,⟨2,0x544e62dbefb2171be,0x110121010001,[.raw 2 0x35dddfd 14 0x134012d012c022408012f020c04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8452.length) := [(0x71e37af1cf79d0d6c,1,43),(0x16c95d261d9ab5ea8dc,3,48),(0x3407319fd721fe4a2,6,39),(0x7d57223a68192bddc6,10,50),(0x78efca79bcf47ad308,12,26),(0x22fb1a2dfb6afd86f0,12,31),(0x11203c4b4619de7264,14,22),(0x190a5b24af894563f8,14,29),(0xabceb3f887b41d8b8,14,39),(0xfbe519265b08207cc,14,44),(0x35e0e954c2790efce6,14,46),(0x4f79298a132e8d6ae0,16,47),(0x5751f1b5fba1dcdc8,16,50),(0x1b0b78ee0c64c9ab8c,17,29),(0x4b42367b270c25e53c,17,36),(0x2f72065985a3d1b76,18,46),(0x7aa60e5cdfd070ac6,18,48),(0x2a64e455995f329fbc,20,51),(0xa06f87f8d72a7596c,21,21),(0xae26ef31a2379aa89c,21,36),(0x32df1878aecffae6e,21,39),(0x1960a2e5d59013d2,21,40),(0x11166c6f8a7e2f4bf6,21,44),(0xac79aeca355cd1ca,21,46),(0x49d1ede440b5428dc4,21,51),(0x16548eb9ee5220e420,21,55),(0x160039576cf816989a,22,46),(0x32a21fe7bd77ef1cce,22,48),(0x289e596c11625d4670,22,52),(0x389b751b8ab47169f4,23,36),(0x8c23d1019df347df10,23,51),(0x27b7d5266284d4bfe0,23,55),(0x7a1dddc048499b920,24,29),(0x69d493b601a3a8e562,24,46),(0xe5f11fdac8ee3123e,24,49),(0x20a2de960f579c19ec,25,25),(0x12b06a292a8622dbf0,25,29),(0x25efd03757a989f256,25,51),(0x6126868f5ae2a4bc46,25,52),(0xc038a24ca608b6a88c,25,54),(0x1f4fc9b7e1932b063c,27,29),(0x1206616963e7b40a54,29,29),(0xca7a58f62fbf273c,29,39),(0x8f42d096f5d9e36706,29,47),(0x367ab700e7aefb17a2,29,51),(0x6ab403bbc33e4f6db8,29,52),(0xe4bb47fd756f560b92,32,46),(0x82f30243b560b74e0,32,55),(0x16c082fd61346a7e0c0,33,36),(0x72e35e06025b958356,33,46),(0x15058e9b7a5fe421a4,33,48),(0xe7b344ed0182825f0e,35,50),(0x1ff8719e729a18c38a,36,38),(0xf998645ac873446dc,36,39),(0x69de94097ec0f11f6,36,40),(0x1a0241b0a85c6c1016,36,42),(0xa0c44419ce852063b,39,52),(0x17932547d36d3153a0,39,54),(0x6e0ef8629493f8700,40,55),(0x47a7da306edbab0b,42,55),(0x3d187c046392eb024b,43,47),(0x123d822f18e7911bdd1,45,46),(0x6102d28f6637db35f9,45,55),(0xeb11b467377a483ee,46,46),(0x6b1ab56db234a8aac2,46,53),(0xafba61bdb48c8b9686,46,54),(0x9e5bbd80c5b8434534,47,47),(0x36d5c93ee7e42ab535,47,48),(0x272960aef3755ad507,47,49),(0xf672d841818f77783,47,52),(0x93023034afa06667d3,47,53),(0x4047e10f6a9d1cbb57,48,48),(0x73e814b921693cbd56,48,50),(0x2da4a4947850f88aa3,49,50),(0x32f7ec5ac8e05ba197,49,54),(0x439364a26b5ad5ca52,51,53),(0xfbea0e44c4e05899ac,52,55)]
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
theorem conclusion : AffineWireTree.Solves t8452 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8452

namespace W113Vega13.C00.N8453
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8453
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8453.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0x557ed870b51be5e7a,0x1001020110001,[.raw 2 0x1f7f5fd 14 0x12d020134012f012c0224020c0a]⟩,⟨2,0x4a6dda9f7a5c394f2,0x1001010120001,[.raw 2 0x1f777fd 8 0x12d020134020104]⟩,⟨2,0x1eebd1f7007ed22c,0x1010200110,[.raw 2 0x3f77fd7 14 0x13702013202240223020c020a0a]⟩,⟨2,0x2f08434e5bf7b4d62,0x110101021100,[.raw 2 0x35ddf5f 8 0x13402012d020104]⟩,⟨2,0x16e99a7eea7a4351e,0x1020111000,[.raw 2 0x3f7f57f 27 0x13302032a02fc2428210a190a18141714100a0f600e0a0d028915]⟩,⟨2,0x77774bbea1732bbd4,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x25766c10e70d007bc,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x24b52da5b4fd6380,0x1010121000,[.raw 2 0x3f7777f 25 0x1330205350a340a300a240221021d0219021502131e0c0f15]⟩,⟨2,0x63d1833a6a1813e4a,0x2010100110,[.raw 2 0x3ff77d7 10 0x137020132020c020a06]⟩,⟨2,0x5088f159fea804eba,0x1010100210,[.raw 2 0x3f777f7 10 0x137020134020c020006]⟩,⟨2,0x245dba300918c6d10,0x110121000111,[.raw 2 0x35ddfd5 24 0x37343730032a6e2408211e1f1e1b1e19080f01cd13013102]⟩,⟨2,0x483be193d607cd630,0x1020100110,[.raw 2 0x3f7f7d7 16 0x137020134012d012c0224020c02030c]⟩,⟨2,0x18a066efac7859854,0x110101011201,[.raw 2 0x35ddd7d 10 0x1340200040137020c04]⟩,⟨2,0x484998598f121c980,0x2100111100,[.raw 2 0x3fdf55f 8 0x13602012c020c04]⟩,⟨2,0x1d911e169da122242,0x1120111000,[.raw 2 0x3f5f57f 35 0xa3701963319320a2e012a7824041f1a1d16180c170a14081001aa190130020c020606]⟩,⟨2,0xe27f7f752da6a768,0x1101111200,[.raw 2 0x3f5d57f 10 0x1360206040130020c04]⟩,⟨2,0x439f1f216824e7c56,0x110121001110,[.raw 2 0x35ddf57 14 0x134012f012c0224020c0a012d02]⟩,⟨2,0x70dfd921e79ec7ecc,0x110101020111,[.raw 2 0x35ddfd5 23 0x5350a340a300a240221021d0219021502130f13013102]⟩,⟨2,0x307a271e2405f3e2,0x101201011001,[.raw 2 0x377dd7d 12 0x1320201370224020c020a08]⟩,⟨2,0x3c188a9f583aaf76e,0x10210100110,[.raw 2 0x3df77d7 12 0x1370224020a060132020c04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8453.length) := [(0x1f01fcd587240d5220,12,26),(0x35454d7e7657854b6,12,41),(0x16152593295a284c4,12,42),(0x39a9ecd5a9500287c,13,29),(0x16d097779bb20ccf4,14,22),(0x1dece5a69943466d8,14,39),(0x1aa4e6093b7cdb6f1c,14,44),(0xd60be7992b66b1dce,14,49),(0x154f20cb229c65f4,15,46),(0x31bbfd24b11335f56,16,50),(0x26e6ecbd941213068,17,25),(0xcbc3dbfef71bbbddc,17,36),(0x10a23b5237386a2412,17,46),(0xb0d13c246e95895bc,18,49),(0x3b4f40e966569e932,18,52),(0x1342490337e03bf8a8,19,52),(0x2440627c88254e48,20,29),(0x51dc52ae86b8c4ac2,20,55),(0x375bcbf4376ffd864,21,29),(0x2f3139631666f4d368,21,36),(0x7ca6f9254a33c78d4,21,37),(0x5032b966d01ec88e,21,40),(0x2d401fe5116c5a74,22,39),(0xda9e626e326ca8a64,22,48),(0x1a7b8f822f29f7cba,22,49),(0x16a14c1a6d6d43f230,22,52),(0x43f3ded7319540610,23,29),(0xd8449d53b9834c9a,23,46),(0xa8d8e2d8c08e502da,23,51),(0x1cb2c08a928c062f6e,24,46),(0x67dfc6ee0db8806de,24,47),(0x7d5a4f0b114cb18ca,24,49),(0x285677b718db32cfc,24,55),(0x2a35db4c078646708,25,29),(0x15c45cdef328b3c70,25,38),(0x3d1307f7a5d510fb6,25,45),(0x2bd73690d36f30860,25,52),(0x96c85773b3a416ea4,26,46),(0xd61fcf88f983554d0,26,49),(0x476a7bbdca210f10,27,49),(0x3e5817a0477b3eb4c,29,29),(0x73308b5afc1c5cf4,29,33),(0xb5e9d7da825d2604,29,39),(0x4b6b779d0e82931a,29,49),(0x997e5920a72b08a34,29,51),(0x1a2a82a404fcd78cca,29,52),(0x25666734229cba47e0,31,36),(0x548dca51af98e3c,31,39),(0xabcce8e7f282bd68c,31,46),(0xb5083aa149fcbe980,32,46),(0x3b29d7fcc71a6fb74,32,50),(0x18d93131f8465be30,33,33),(0x510a867c3889f02c4,33,36),(0x140d838e088ad82316,33,46),(0xee5ea68576cfb6e9e,33,48),(0xa789f2379aa6d68b6,36,38),(0x26fd9c4eed3075670,36,39),(0x4f6c60841578d7ea,36,42),(0x458b804e0a097cdd2,38,46),(0xaacf863fad38964d,38,51),(0x1718fa9da1c58734,39,51),(0x3602487e1b177fa04,39,52),(0xcba702a57523845e,39,54),(0xaee763e4b3ab3c54,40,49),(0x34fb8e44e02144f77,40,51),(0x1f37588af0da7dd43,41,50),(0x216bf25bd995fdb93,42,46),(0x7adb6197663cda5e,42,49),(0x5dc9a36ba5066149,47,52),(0xcf69f708e33e46d33,48,48),(0x410bea03ba927c641a,55,55)]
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
theorem conclusion : AffineWireTree.Solves t8453 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8453

namespace W113Vega13.C00.N8455
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8455
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8455.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0xe58a99fdcab264984682,0x1001010102110,[.raw 2 0x1f777d7 8 0x12f020c04013502]⟩,⟨2,0x86570ee249fce5f62e26,0x1020111000,[.raw 2 0x3f7f57f 27 0x13302022a012902fc2428210a190a18141714100a0f6a0e028915]⟩,⟨2,0xa65c41a5c5be492e6dfc,0x1001020111000,[.raw 2 0x1f7f57f 25 0x131022330012a01265a240a2104200e1f121b0e19040e7315]⟩,⟨2,0x72562691d0ecfb18ed10,0x1001010121000,[.raw 2 0x1f7777f 21 0x1310205300a2402210220041d02190a0c14020f11]⟩,⟨2,0x67c881b757d412785706,0x100101211100,[.raw 2 0x37ddd5f 10 0x12b0206040134020a04]⟩,⟨2,0x1d3447020e7802b8ca752,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x11d10ff1b0a705d8241a2,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x14666023b134c1f20bc3c,0x1001010200011,[.raw 2 0x1f77ff5 22 0x13402012a012901280127012614214620141a01af11]⟩,⟨2,0x1015920fd5998a2b646b8,0x110101011002,[.raw 2 0x35ddd7f 8 0x135020134020204]⟩,⟨2,0xb13ac2395e4e573d1b48,0x110101012001,[.raw 2 0x35dddfd 8 0x13502012f020c04]⟩,⟨2,0x6417f3d4f89a56a1670a,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x24e17fc4eff9d73202ba,0x1011010200011,[.raw 2 0x1d77ff5 10 0x134020a04012b020604]⟩,⟨2,0xe8377198f914c5fe5cb0,0x1010102110,[.raw 2 0x3f777d7 8 0x12f020135020c04]⟩,⟨2,0x154a2b2381914ffb6336a,0x110101020111,[.raw 2 0x35ddfd5 21 0x5300a2402210220041d02190a0c14020f11013102]⟩,⟨2,0x1ba754c361eed717160c,0x110121000111,[.raw 2 0x35ddfd5 25 0x2330012a01265a240a2104200e1f121b0e19040e7315013102]⟩,⟨2,0xf077a976d01048973158,0x110021000111,[.raw 2 0x35fdfd5 32 0x1300206041934193201a53101280127019624241d2e1810170a14101001ff17]⟩,⟨2,0x86e9dc025208b6e89fbc,0x120111100,[.raw 2 0x3fdf55f 12 0x1330224020206012c020c04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8455.length) := [(0x339c32dfa6d1f414f30e4,1,33),(0x11d163bc16cab68ccf0d10,3,48),(0x737f6587d9041d593abe,6,38),(0x62d1f4ae917b69d1ceca,10,39),(0x480fb922f3b8f0cedc2cc,12,18),(0xdb13ca4be0442177114dc,12,26),(0x14525ccfc3cc3023829e4,12,33),(0x6387e094d198ef8793c0,12,40),(0x2f742a1553882babf9688,13,50),(0x33a16fcaa4a849e51640,14,14),(0xd2d26471f2b765a612ac,14,29),(0x7251d3387b179d5b2ec6,14,39),(0x34fda4ca54c5698d467d2,14,48),(0x204c0ce078577ebee7c1e,14,52),(0x1c35460efaa7251e3e22,15,46),(0x837e8c61eb2363b48a18,16,33),(0x22fcb249a2e4586384004,16,47),(0xcb490406e1d484ca828,17,24),(0x4e34db642815cc1e27c0,17,25),(0x184a7ea9603af2a446610,17,32),(0x18cb15d44d635bb017be4,20,36),(0x1ceb097cfb2b9bf55a0,20,39),(0x14adc164460e05672744,21,21),(0x5577eff9a87c5522cdc0,21,23),(0x7cca2fa1eb57b510ce24,21,29),(0x4e58227788271cc736a,21,42),(0x1459d2e4bfaa65ff16432,21,45),(0x421238fe157a93a30abfc,21,46),(0x19cf514214d65affcb0b8,21,52),(0x5643d2313fe0fdb404d9c,22,36),(0x954a756fa9071143cfc,22,46),(0x3220f2cc086f1110e4836,22,48),(0xded45dbff1695da5a2b0,23,32),(0x300851d1bc0e5a11738ac,23,36),(0x3d8f3770574e11c3736a6,23,51),(0x299d06df3da471728b638,24,29),(0x19adc1f314c5c9bf3e1e0,24,36),(0x6a825be666d61162a282,24,39),(0x685a9880cf38b9e065bfc,24,46),(0x493ac4f26c9c08442baf8,24,49),(0x15d58551b5fce4f7d1d84,24,51),(0x6c0708d1fbb12a25c79ee,24,52),(0xe38db1efb053cc5fe25c,25,29),(0xf9f2122e4fb46d44081a,25,50),(0xe109e8e992aa866cb4b2,25,51),(0x4ba27cca05f8017d85c3a,26,49),(0x21a518074b64a10d952ce,26,52),(0x41005b95fdf052d74ec0,27,29),(0xe8b21d5a506c00fe926c,29,29),(0xc7f8b5c23b85de4a5c6,29,39),(0xa8cdab9183350a48b2e,29,42),(0x767dda3bb89d80748db26,29,47),(0x33013f5d2e5b3d94130c,29,52),(0xb78ccffbea8c16e5fd6,31,53),(0x60e0132561adcf07be80c,32,46),(0x7f558f48af88fd2ca492,32,50),(0x308698d567949c6615922,32,52),(0x63976040949ae0a940e0c,33,36),(0x32d7e8bcfcd8a1bebce4,33,39),(0x16a32c0f5f4ddca86acda,33,52),(0x1787790848b9d2982151a,36,38),(0x7ad53131fb23c77f2f3,38,46),(0xf8db25c3c9f99317cc7,38,51),(0x46bdf88a2ded8df400d,38,53),(0x2005c6cf43af5b51d083,39,51),(0x80363d5ecd0dd9f69800,40,53),(0x65d0f19decbb6470cac77,43,43),(0x113b365574f419a50e71d,45,45),(0x340c5cf82a1f55d33bba7,47,47),(0x2410124da10ca9bca5e40,47,48),(0x117d90a2409ee37c32ad1,48,48),(0x6c632419880913dfa3df4,48,50),(0x25d23ff6cfd490bdf7d75,49,50),(0x1b079ff963b5b8ff1bc32,51,51),(0x87120e0fc09ab6d7a4a97,53,53)]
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
theorem conclusion : AffineWireTree.Solves t8455 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8455

namespace W113Vega13.C00.N8456
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8456
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8456.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x633f2c9de43f7fda,0x1001010200110,[.raw 2 0x1f77fd7 12 0x13502013202240223020a08]⟩,⟨2,0x18afd40b082d779c,0x1020111000,[.raw 2 0x3f7f57f 27 0x13302022a012902fc2428210a190a18141714100a0f6a0e028915]⟩,⟨2,0x372293a2adc47fc0,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0xd6685df58380bf4,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x1f321b3cdc67bcde,0x1010121000,[.raw 2 0x3f7777f 21 0x133020535052d0a2404210220021d020e140c0a11]⟩,⟨2,0x139232530082536a,0x1001010121000,[.raw 2 0x1f7777f 19 0x131020535052d0a2404210220021d020e0a0f]⟩,⟨2,0xf926d1b7a6b83c,0x100100211100,[.raw 2 0x37dfd5f 10 0x12b020134020a020606]⟩,⟨2,0x11d999a525d27c4c,0x100101211100,[.raw 2 0x37ddd5f 10 0x12b0206040134020a04]⟩,⟨2,0x10c0236c1c25432a,0x110100211100,[.raw 2 0x35dfd5f 23 0x53505310a2e052d04210220021d020f0f110134020604]⟩,⟨2,0x43e30e27be616c02,0x1010211000,[.raw 2 0x3f77d7f 21 0x133020f2e1e240a23042106150613040e140c1911]⟩,⟨2,0x5456443f6fb414ea,0x1001010200011,[.raw 2 0x1f77ff5 22 0x13402012a012901280127012614214620141a01af11]⟩,⟨2,0x14ffe1d39981d9a6,0x110021000111,[.raw 2 0x35fdfd5 32 0x1300206041934193201a53101280127019624241d2e1810170a14101001ff17]⟩,⟨2,0x1c1813b03ed26664,0x1110021000111,[.raw 2 0x15fdfd5 33 0x130020c020606233401af33232e012778240e1f041e2e1d2e181217041001dc17]⟩,⟨2,0x1278a78e1f9f5ea,0x1011010200011,[.raw 2 0x1d77ff5 10 0x134020a04012b020604]⟩,⟨2,0x3fb9178a428e45b2,0x110101020111,[.raw 2 0x35ddfd5 19 0x535052d0a2404210220021d020e0a0f013102]⟩,⟨2,0x13be918c82a552b6,0x112101011001,[.raw 2 0x35ddd7d 8 0x132020a04013502]⟩,⟨2,0xb3531d03d637ee,0x1120111000,[.raw 2 0x3f5f57f 33 0x233401af33232e012778240e1f041e2e1d2e181217041001dc170130020c020606]⟩,⟨2,0x2f76c5918beff660,0x120111100,[.raw 2 0x3fdf55f 12 0x1330224020206012c020c04]⟩,⟨2,0xc5334a396255d34,0x1002010100110,[.raw 2 0x1ff77d7 8 0x135020132020a04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8456.length) := [(0x1732042610c3a5acc,2,52),(0x11035f05be97e4a9c,3,31),(0x4d3c718bd3cb76d1a,3,48),(0xb8e213d8bfdfb3ac,6,32),(0x24cfb3a2f4a97352,6,38),(0x694aab3bc137450,6,40),(0x42e6fb19e782132,10,39),(0x8cd9f1845ce429a,10,40),(0x5de1e48e7dbd9054,12,14),(0x1240e9ddb3d9b75f0,12,17),(0x254ef9e52ba4d2730,12,26),(0x44853987553a86050,12,33),(0xfc51e8760551f22,12,38),(0x189b8e1d9063b698,12,40),(0x39dc3fb157e5f7b4,13,50),(0xb29876f096db590,14,29),(0x98f2d0aa09f3a04,14,39),(0xc9632341c2e97402,14,44),(0x99f779dcebd84acc,14,52),(0x24e5cb5fb1e65726,15,46),(0x5cc6a380434c5f6,19,50),(0x2bd6f200d7b35e,20,39),(0x25a2d1c916d138e8,21,21),(0x4283f5a0b53e19fc,21,29),(0x26816bd2dbfca8aac,21,36),(0x602276719c9fb1e,21,40),(0x2a21502d99431158,21,51),(0x3a56f6ee472d876,21,52),(0x15d2955a1e2d3718,22,29),(0xab4a88370a486c04,22,36),(0x4996e796dcaf3cf6,22,48),(0xa69e962151944c3a,22,52),(0x2a5e64a147f57c6c,23,46),(0x19c9cc7a05088328e,23,49),(0x78856af61305538,23,51),(0x9465999e7cb50e90,24,29),(0x239ce47748b35676c,24,36),(0x93a8e5b004ec4ce,24,39),(0xb10e86c074f3dfec,24,46),(0x5de8895a62600b62,24,49),(0x6c36a358ccebb44e,24,51),(0x8a87a0a7e8b49a7c,24,52),(0xe2298741dddaaef0,25,50),(0x2f958856323a672e,25,51),(0x613f2f332cadcdbe,27,46),(0x41c0c842069dcb50,29,29),(0x2dda99d0b512488,29,32),(0x41566fb5b8279480,29,33),(0x39c158ad43402646,29,49),(0x2997cc55e5ab4a6e,29,50),(0x1159e3a42868e95c,31,31),(0x4d666de4abdd44a4,31,36),(0xc328d26122acccda,32,46),(0x5cae823bdda64054,32,50),(0x4d7324461a36dfe,33,39),(0x14ec7a423ce4c976e,33,46),(0x775b96148c50dec6,33,47),(0x33692b66381bd1e8,33,49),(0x156adfe8dec74efe,33,50),(0xf80c49db5210b4a,33,52),(0xdd944da90bfdc252,33,53),(0x4055e29d590692ac,35,50),(0x10a4e7b1d245b3d6,36,39),(0x35ebd45b0420a4766,36,50),(0x2c7cbcce6b46355a,38,46),(0x512d010ddeed23e,40,46),(0x1052efd278037d15,40,50),(0x4abf911e2f2557d,41,50),(0x2ddf9f37381d67893,45,46),(0xac9916f5a61a285b,45,49),(0x12f42a14724698447,48,50),(0x53efc9cc883b4856,51,51),(0x335c84812b8193ca5,53,53)]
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
theorem conclusion : AffineWireTree.Solves t8456 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8456

namespace W113Vega13.C00.N8458
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8458
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8458.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x22615,0x110101021100,[.raw 2 0x35ddf5f 8 0x13402012d020104]⟩,⟨2,0x3230f,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,69716,0x110101201110,[.raw 2 0x35ddf57 10 0x12e0206020106012d02]⟩,⟨2,45297,0x1001010121000,[.raw 2 0x1f7777f 19 0x131020533053002210220021d021902180a0f]⟩,⟨2,25644,0x110121001110,[.raw 2 0x35ddf57 14 0x134012f012c0224020c0a012d02]⟩,⟨2,95452,0x110101020111,[.raw 2 0x35ddfd5 19 0x533053002210220021d021902180a0f013102]⟩,⟨2,0x328d3,0x1010101210,[.raw 2 0x3f77777 10 0x12f0201340133012d06]⟩,⟨2,17384,0x110100201100,[.raw 2 0x35dff5f 22 0x12e02012a01290128012701261421141a461901af11]⟩,⟨2,14666,0x1110101010201,[.raw 2 0x15dddfd 10 0x1340133012d06012f02]⟩,⟨2,77707,0x1000120111100,[.raw 2 0x1fdf55f 10 0x1310224020206012c02]⟩,⟨2,10573,0x1001121111000,[.raw 2 0x1f5d57f 30 0x1e13401e13101290e2701c8240a21281d5a193218018c1704bf15013002]⟩,⟨2,90098,0x110020000111,[.raw 2 0x35fffd5 30 0x1300201e13401e13101290e2701c8240a21281d5a193218018c1704bf15]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8458.length) := [(8124,0,0),(14722,0,1),(15230,0,2),(16089,0,3),(14882,0,4),(15252,0,5),(15651,0,6),(16847,0,7),(16110,0,8),(16027,0,9),(16806,0,10),(15240,0,11),(15395,0,12),(8392,1,1),(16222,1,2),(15183,1,3),(16268,1,4),(16378,1,5),(15859,1,6),(14681,1,7),(15522,1,8),(15535,1,9),(14458,1,10),(16214,1,11),(15901,1,12),(8026,2,2),(15565,2,3),(16301,2,4),(16038,2,5),(15979,2,6),(14822,2,7),(15532,2,8),(15523,2,9),(15324,2,10),(15767,2,11),(16047,2,12),(7646,3,3),(14900,3,4),(15817,3,5),(15574,3,6),(16319,3,7),(16269,3,8),(16320,3,9),(15767,3,10),(15096,3,11),(15086,3,12),(0x15c244,3,14),(0x247138,3,45),(0x90014,3,48),(0x361a36,3,52),(7858,4,4),(16305,4,5),(15413,4,6),(15062,4,7),(16449,4,8),(16338,4,9),(14340,4,10),(15528,4,11),(15548,4,12),(7852,5,5),(15793,5,6),(14950,5,7),(15558,5,8),(15577,5,9),(15608,5,10),(15643,5,11),(16207,5,12),(7789,6,6),(15544,6,7),(16175,6,8),(16214,6,9),(15807,6,10),(15123,6,11),(15732,6,12),(0x15dc4b,6,29),(0x10200b,6,46),(0x3e06e,6,51),(8576,7,7),(15329,7,8),(15346,7,9),(16839,7,10),(15978,7,11),(15287,7,12),(7489,8,8),(15057,8,9),(16528,8,10),(15632,8,11),(16151,8,12),(7526,9,9),(16543,9,10),(15677,9,11),(16206,9,12),(8445,10,10),(14368,10,11),(14975,10,12),(8456,11,11),(15376,11,12),(7808,12,12),(0xfece8,12,36),(0x1bfe49,12,52),(35078,14,29),(4294,14,39),(0x61a9c,14,47),(21591,17,29),(0x29385,17,46),(0xcce3c,18,36),(2345,20,39),(11298,21,39),(0x7d33f,21,49),(0xdd3a4,22,36),(0x315d6,22,46),(0x3b0b2,22,50),(0x9b8d6,23,36),(0x3c43d,24,36),(15818,24,39),(0x80ebe,24,46),(0x2e205,24,49),(0xdf8be,25,36),(0x731f4,25,49),(0x78228,25,50),(0x29836,25,52),(0x846a6,26,36),(0x73e70,26,46),(85644,27,29),(0x19245,28,46),(18396,29,29),(75420,29,33),(2528,29,39),(0x19bc4,29,43),(0x22052,29,47),(0x20c92,29,50),(99530,29,51),(0x3ae28,29,52),(0x62701,31,46),(0x71c9a,32,36),(0x8982c,32,46),(59064,32,49),(0x27d02,33,36),(85937,33,46),(0x3cacd,33,49),(0x31726,35,50),(0x79bf2,35,51),(0x6e45f,36,45),(0x106843,36,49),(0x573a41,36,52),(22194,39,48),(46855,39,52),(0x37ba3,43,51),(0x36767,44,47),(74974,44,50),(0xfe7cf,44,51),(0xc478c,44,52),(0x43c97,45,47),(0x7d34a,45,49),(0xaea68,46,50),(0x3ba20,46,52),(0x5b530,47,49),(0x49091,48,50),(0xf23ed,48,51),(0x279fdf,49,50),(0x9ab74,51,51),(0x880f0,51,52)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(109,![23,-29,-9,9,-17,3,16,14,11,11,40,-39,-7]),(252,![8,-10,7,-11,21,40,24,-37,-14,-14,-3,-13,1]),(444,![19,-11,-17,37,28,-27,8,2,-40,-40,35,31,24]),(410,![40,-14,-3,9,-7,2,-17,-7,3,3,-23,9,-5]),(0x1f7e7,![2,2,-1,-2,0,-1,3,2,0,0,-2,-2,4]),(708,![10,-30,-12,-6,-13,27,40,6,2,2,17,-25,-12]),(380,![29,-26,-25,23,-10,-33,-11,40,-18,-18,27,28,-3]),(422,![13,-21,8,14,30,-3,14,-39,-13,-13,14,5,40])]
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
theorem conclusion : AffineWireTree.Solves t8458 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8458

namespace W113Vega13.C00.N8460
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8460
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8460.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x3e45a39b2097968a,0x2001010111000,[.raw 2 0x3f7757f 6 0x13102013302]⟩,⟨2,0x1a574cc0da82f742c,0x200100111100,[.raw 2 0x3fdf55f 10 0x12b0201330131012c06]⟩,⟨2,0x2a94a40ab4625e446,0x1001010121000,[.raw 2 0x1f7777f 19 0x131020533053002210220021d021902180a0f]⟩,⟨2,0x492824298882d16a,0x100101211100,[.raw 2 0x37ddd5f 10 0x12b0206040134020a04]⟩,⟨2,0x315225581cf800c,0x110100211100,[.raw 2 0x35dfd5f 10 0x12e0204040134020604]⟩,⟨2,0x10861cf3db869ff16,0x110021000111,[.raw 2 0x35fdfd5 32 0x1300206041934193201a53101280127019624241d2e1810170a14101001ff17]⟩,⟨2,0x106ad193a5cc4c8e4,0x110101211100,[.raw 2 0x35ddd5f 22 0x12a012901280127012614214620141a01af11013402]⟩,⟨2,0xcc3a8acbee9f10f8,0x1001010200011,[.raw 2 0x1f77ff5 22 0x13402012a012901280127012614214620141a01af11]⟩,⟨2,0x35bf0a1e1e128060,0x1110101012001,[.raw 2 0x15dddfd 6 0x13502012f02]⟩,⟨2,0x56751fd8d515e47c,0x110121000111,[.raw 2 0x35ddfd5 25 0x2d3346300126018c241220241f361b2419080f01fa13013102]⟩,⟨2,0x35555896f86815ac,0x110101020111,[.raw 2 0x35ddfd5 19 0x533053002210220021d021902180a0f013102]⟩,⟨2,0x1bb92817675b3c50,0x1011010200011,[.raw 2 0x1d77ff5 10 0x134020a04012b020604]⟩,⟨2,0x1851225db0ffebaac,0x1010102110,[.raw 2 0x3f777d7 6 0x12f02013502]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8460.length) := [(0xcdcf2092cf78cd4d6,1,47),(0x7ebe9aa8537ec37ba,2,51),(0xf3fa297853ce00af2,2,52),(0x1758fcde464b443720,3,48),(0x246f01bfb6e38a68,6,31),(0x82a9fd3d6a2dcea14,6,32),(0xc878a4f8ac26448,6,38),(0x12bb5ba62bca30ff6,6,39),(0x16f3de72099f8c98,6,40),(0x54d34e3f4aefb6ea,10,39),(0x1303cb9d8c50b458f0,12,33),(0x3c9b3b197b002de18,12,48),(0x13ec1613ec38b1f48,14,14),(0x956fda4cd3bd14fc,14,29),(0x1ec919b641082d3a,14,39),(0x1c88ccfe290c4150a,14,46),(0xb30d5697479b495c,14,49),(0xf31e2a167fc5e29e,15,49),(0x16f61317bf049823c,17,29),(0x1cfada15decc9038c,17,43),(0x51d751dcee99cca4,20,24),(0x32f3d24b98cc9de50,20,36),(0x1567e9e1934ea8fe6,20,48),(0x1049f18f81054d3c,21,21),(0x6731f98d136ecf30,21,23),(0x34a4b445724dcb78,21,24),(0x190ad12e32b33223c,21,29),(0x5f4ce42c4b9a788a0,21,36),(0xc607550689df54d2,21,45),(0x2aa3f5b4848b55892,21,46),(0x3af150c0b492b82e8,22,36),(0x39d7530df7af706c0,22,52),(0x36d2f2dc1b32dccc8,23,49),(0x661e2344b7b1528c,24,24),(0x16f40c9bcd7d1bf80,24,29),(0x5baf3d4814073e52,24,39),(0x6b2e19ecc122d601e,24,46),(0x5ea51ad0a5acf8250,24,49),(0x83eb17096f1e3bac0,24,52),(0x414a099135958282,25,46),(0x2b54e5abbf65cfd4c,25,50),(0x1a9a34abfb8bc2a12,26,49),(0xd5c5302a668c59c,27,29),(0x1aced7d541a3f7f46,27,46),(0x20af8cd6c637d9bb0,29,29),(0x5a2e6180075a129dc,29,47),(0x2f396a0312e2a2ba,29,50),(0xacac6927c0691806,29,51),(0x4cdc0bc94d38c3e,31,39),(0x3cfe5019b4709a73a,31,49),(0x2ee14565e66a9bc4c,31,53),(0x7bd053ef7dda0310,32,36),(0x8946e79bdb2821bae,32,46),(0x3c7a773314f9525ac,32,49),(0x2bf9ac540e0b52dd4,32,50),(0x16009cda26ea2e394,32,53),(0x2d4798872133b3324,33,36),(0x8b8ecf9ef759dd8e,33,43),(0x3b678b56eb5e364f6,33,46),(0xae5417fadc9ab888,33,47),(0x16dbaf0e156a13fea,33,49),(0xa202ec8dc59adfa,33,52),(0x1a86d3cd10de106144,36,50),(0x18898bb6aeade16,38,46),(0xd30f436fadf39e7,39,47),(0x4e256ea6249c2aa5,39,48),(0x455dd1f76b244d70,40,53),(0x279c5a0464780acc7,43,47),(0x7365c3c9e9376caca,43,51),(0x25222aa324877bb86,44,50),(0x4d76b957d340461ac,45,46),(0x5bb674f5efe0cb7ad,45,49),(0x2c97efa7130ef2153,45,50),(0x488992bd9f28732a5,46,48),(0x4574d7e1b1cc99ed9,47,47),(0x53d16640adc4bd6cb,47,48),(0x5c57316e206bafda,47,51),(0x8ef581bab4bcae132,48,50),(0xdd0cec047c861670,48,52)]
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
theorem conclusion : AffineWireTree.Solves t8460 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8460

namespace W113Vega13.C00.N8461
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8461
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8461.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0xca0a6fb853fdb58c,0x1010200110,[.raw 2 0x3f77fd7 16 0x1350201330132013102240223020a0c]⟩,⟨2,0x78350d8f05d7b886,0x1001010200110,[.raw 2 0x1f77fd7 16 0x1350133013106013202240223020a08]⟩,⟨2,0xf193ea938152c09e,0x2001010111000,[.raw 2 0x3f7757f 6 0x13102013302]⟩,⟨2,0x899233eac3bfc1f0,0x1002010111000,[.raw 2 0x1ff757f 12 0x13102013501330132020a08]⟩,⟨2,0x1634953972d78d5ce,0x200100111100,[.raw 2 0x3fdf55f 10 0x12b0201330131012c06]⟩,⟨2,0x12a9d1b4ee02a566,0x1200100111100,[.raw 2 0x1fdf55f 10 0x1330131012b06012c02]⟩,⟨2,0xd6f7665bf8deb440,0x1001010121000,[.raw 2 0x1f7777f 19 0x131020533053002210220021d021902180a0f]⟩,⟨2,0x40afbacf5fb6a652,0x100101211100,[.raw 2 0x37ddd5f 10 0x12b0206040134020a04]⟩,⟨2,0x54f0b7a87d89434a,0x2010100110,[.raw 2 0x3ff77d7 12 0x13502013301320131020a08]⟩,⟨2,0xd27fc0cdb09c93c,0x110100211100,[.raw 2 0x35dfd5f 10 0x12e0204040134020604]⟩,⟨2,0x1ced558467f341ec,0x110101211100,[.raw 2 0x35ddd5f 22 0x12a012901280127012614214620141a01af11013402]⟩,⟨2,0x142f088486f687396,0x1001010200011,[.raw 2 0x1f77ff5 22 0x13402012a012901280127012614214620141a01af11]⟩,⟨2,0xe4d9c3b9cf07e060,0x110021000111,[.raw 2 0x35fdfd5 32 0x1300206041934193201a53101280127019624241d2e1810170a14101001ff17]⟩,⟨2,0xc38fd0471ea2e30,0x1110021000111,[.raw 2 0x15fdfd5 20 0x133013101300206080135013201310224020a0a]⟩,⟨2,0xbdd029e44ea1803e,0x110101020111,[.raw 2 0x35ddfd5 19 0x533053002210220021d021902180a0f013102]⟩,⟨2,0x1aa075a3be2f0390,0x110101211001,[.raw 2 0x35ddd7d 16 0x13202240223020a0801350133013106]⟩,⟨2,0x4f4bff8d2fd40864,0x1000120111100,[.raw 2 0x1fdf55f 10 0x1310224020206012c02]⟩,⟨2,0x14e23df436610226,0x1001011200011,[.raw 2 0x1f75ff5 10 0x134020604012e020404]⟩,⟨2,0x5a62063c92eba3a2,0x1112101011001,[.raw 2 0x15ddd7d 12 0x13301320131020a08013502]⟩,⟨2,0x595b9f05267f022,0x110121011001,[.raw 2 0x35ddd7d 20 0x132013101300224020a02060c01350133013106]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8461.length) := [(0x54d5abf9384eb6aac,3,31),(0x128b7aafc28436ce0a,3,48),(0x59b47d51da0ebe74c,6,32),(0x2eba53195f72775e,6,38),(0x393ae67da1e67186,6,40),(0x684a483581e048fc,10,39),(0x98e4057aadedbd0e,10,40),(0x39158ab0c51dd9cd0,12,27),(0x140321244188aaaa34,12,33),(0xec31ca31edd4e77c,13,50),(0xb053117f01964d8,14,14),(0x23347eb82be24e50,14,39),(0x2b85e83f39b92fb90,14,44),(0x85c25502866ad0bc,14,46),(0x145fc230c3283b888,14,51),(0x1e35d64087b711770,14,52),(0xece9d3352d24150a,15,51),(0x46b9fda78f6ce5a,17,46),(0x815f759ebf6d4ca4,21,21),(0x10017991439cfc95c,21,29),(0x8b5ed4d232df28f5c,21,36),(0x33a558fefb489e,21,40),(0x19174a1ce5487282a,21,45),(0xca1fa54399d75480,21,49),(0x7f978d45d055a058,22,29),(0x3b07ecfba02c84808,22,36),(0x13dce85448a472bcc,22,48),(0x22353cbf904baf1c0,22,52),(0x993b8407877b46b0,23,46),(0x49cfe8bc19125dda6,23,49),(0x2233edabbd4d9fdcc,24,29),(0x6dbdc85938017f630,24,36),(0x2bf035c66e567620,24,39),(0x405b58b4c4eb7e38e,24,46),(0x3e60a64f5341da718,24,49),(0x39f0830ed47ee3954,24,52),(0x38f405c566e51b0dc,25,50),(0x8b400b622627ba8c,26,46),(0x7b11f731765430a7c,26,49),(0x56701c45a8cab1ef4,26,51),(0x27e056691aa543ee,27,49),(0xda95c26c9462573c,29,29),(0x1785853daebac1504,29,33),(0xc6c8040cdbf3f4dc,29,50),(0x182618e3e2c107ce0,29,51),(0x436c1f53896098e8,31,31),(0x1cd93fee37dbf6dc4,31,36),(0xfa1816cee37b879e,31,46),(0x2a8f65f58f48164c,32,32),(0x4e24e3a8d48e0c456,32,46),(0x1df7fb7c0257a3584,32,50),(0x8367a4c0f278e4a,33,39),(0x3f11d25f4a7ce1f66,33,46),(0x21f61f688ca7faa22,33,47),(0x84039ce426d213e0,33,49),(0x18e4fd160c7ed599e,33,52),(0x2c080d72c3fd997a8,33,53),(0x3d356edfa60d629c,35,50),(0x35ad1e74aac89220,36,39),(0xb1213cb18ada948f6,36,50),(0x6bb24a6dab207f3e,38,46),(0x2e1b9e4a2435bd7a,38,49),(0x4b49c022e165baea,38,51),(0x43be1c5aab893876,40,50),(0x20146b7b76fc91b5,41,50),(0x322b2f3ad1c7c399b,43,51),(0xcf006387a02c64b1d,45,46),(0x18fe11225d91ff16b,45,52),(0x5a46ee620e63ee5c1,48,50),(0x15cfcf3a62976de5f,48,51),(0x554cbd49ed77fceaf,51,53),(0xa6b5e979febd108e3,53,53)]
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
theorem conclusion : AffineWireTree.Solves t8461 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8461

namespace W113Vega13.C00
open QuadraticCertificate FlatCases
theorem solve8461 : AffineWireTree.Solves t8461 goal := N8461.conclusion
theorem solve8460 : AffineWireTree.Solves t8460 goal := N8460.conclusion
theorem solve8459 : AffineWireTree.Solves t8459 goal := AffineWireTree.combine t8459 l8459 goal solve8460 solve8461
theorem solve8458 : AffineWireTree.Solves t8458 goal := N8458.conclusion
theorem solve8457 : AffineWireTree.Solves t8457 goal := AffineWireTree.combine t8457 l8457 goal solve8458 solve8459
theorem solve8456 : AffineWireTree.Solves t8456 goal := N8456.conclusion
theorem solve8455 : AffineWireTree.Solves t8455 goal := N8455.conclusion
theorem solve8454 : AffineWireTree.Solves t8454 goal := AffineWireTree.combine t8454 l8454 goal solve8455 solve8456
theorem solve8453 : AffineWireTree.Solves t8453 goal := N8453.conclusion
theorem solve8452 : AffineWireTree.Solves t8452 goal := N8452.conclusion
theorem solve8451 : AffineWireTree.Solves t8451 goal := AffineWireTree.combine t8451 l8451 goal solve8452 solve8453
theorem solve8450 : AffineWireTree.Solves t8450 goal := N8450.conclusion
theorem solve8449 : AffineWireTree.Solves t8449 goal := AffineWireTree.combine t8449 l8449 goal solve8450 solve8451
theorem solve8448 : AffineWireTree.Solves t8448 goal := N8448.conclusion
theorem solve8447 : AffineWireTree.Solves t8447 goal := AffineWireTree.combine t8447 l8447 goal solve8448 solve8449
theorem solve8446 : AffineWireTree.Solves t8446 goal := AffineWireTree.combine t8446 l8446 goal solve8447 solve8454
theorem solve8445 : AffineWireTree.Solves t8445 goal := AffineWireTree.combine t8445 l8445 goal solve8446 solve8457
theorem solve8444 : AffineWireTree.Solves t8444 goal := N8444.conclusion
theorem solve8443 : AffineWireTree.Solves t8443 goal := N8443.conclusion
theorem solve8442 : AffineWireTree.Solves t8442 goal := AffineWireTree.combine t8442 l8442 goal solve8443 solve8444
theorem solve8441 : AffineWireTree.Solves t8441 goal := N8441.conclusion
theorem solve8440 : AffineWireTree.Solves t8440 goal := AffineWireTree.combine t8440 l8440 goal solve8441 solve8442
theorem solve8439 : AffineWireTree.Solves t8439 goal := N8439.conclusion
theorem solve8438 : AffineWireTree.Solves t8438 goal := N8438.conclusion
theorem solve8437 : AffineWireTree.Solves t8437 goal := AffineWireTree.combine t8437 l8437 goal solve8438 solve8439
theorem solve8436 : AffineWireTree.Solves t8436 goal := N8436.conclusion
theorem solve8435 : AffineWireTree.Solves t8435 goal := AffineWireTree.combine t8435 l8435 goal solve8436 solve8437
theorem solve8434 : AffineWireTree.Solves t8434 goal := AffineWireTree.combine t8434 l8434 goal solve8435 solve8440
theorem solve8433 : AffineWireTree.Solves t8433 goal := N8433.conclusion
theorem solve8432 : AffineWireTree.Solves t8432 goal := N8432.conclusion
theorem solve8431 : AffineWireTree.Solves t8431 goal := AffineWireTree.combine t8431 l8431 goal solve8432 solve8433
theorem solve8430 : AffineWireTree.Solves t8430 goal := AffineWireTree.combine t8430 l8430 goal solve8431 solve8434
theorem solve8429 : AffineWireTree.Solves t8429 goal := AffineWireTree.combine t8429 l8429 goal solve8430 solve8445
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

theorem solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1.H1 := by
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
    have v7441 : Valid t7441 x := by
      refine push_valid 38 t5985 ⟨negLinear l5985, true⟩ x v5985 ?_
      change 0 < evalLinear (negLinear l5985) x
      rw [evalLinear_neg, e5985]
      exact neg_pos.mpr (hneg 4819 (by decide))
    have e7441 : evalLinear l7441 x = signedMass w 7505 := eval_mask w 7505 l7441 (by decide +kernel)
    have v8427 : Valid t8427 x := by
      refine push_valid 38 t7441 ⟨negLinear l7441, true⟩ x v7441 ?_
      change 0 < evalLinear (negLinear l7441) x
      rw [evalLinear_neg, e7441]
      exact neg_pos.mpr (hneg 7505 (by decide))
    have e8427 : evalLinear l8427 x = signedMass w 3207 := eval_mask w 3207 l8427 (by decide +kernel)
    have v8428 : Valid t8428 x := by
      refine push_valid 38 t8427 ⟨l8427, false⟩ x v8427 ?_
      change 0 ≤ evalLinear l8427 x
      rw [e8427]
      exact hpos 3207 (by decide)
    have e8428 : evalLinear l8428 x = signedMass w 4792 := eval_mask w 4792 l8428 (by decide +kernel)
    have v8429 : Valid t8429 x := by
      refine push_valid 38 t8428 ⟨l8428, false⟩ x v8428 ?_
      change 0 ≤ evalLinear l8428 x
      rw [e8428]
      exact hpos 4792 (by decide)
    exact solve8429 x (fun j => hw.nonneg _) (weights_mass w hw) v8429
  obtain ⟨s, h0, hm, he⟩ := hs
  refine ⟨s, h0, hm, ?_⟩
  rw [quadratic_eq_classical] at he
  exact he
end W113Vega13.PhysicalCase

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1.H1 := W113Vega13.PhysicalCase.solution
