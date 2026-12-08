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
def t8462 := AffineClosure.negative t8428 l8428
def l8462 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,1]
def t8554 := AffineClosure.negative t8462 l8462
def l8554 : Linear 13 := ![-1,-1,1,1,1,-1,1,-1,1,-1,1,1,-1]
def t8555 := AffineClosure.positive t8554 l8554
def t8556 := AffineClosure.negative t8554 l8554
def l8556 : Linear 13 := ![1,1,1,-1,-1,-1,1,-1,1,-1,-1,1,-1]
def t8557 := AffineClosure.positive t8556 l8556
def l8557 : Linear 13 := ![-1,-1,1,-1,1,1,-1,1,-1,1,-1,-1,1]
def t8558 := AffineClosure.positive t8557 l8557
def l8558 : Linear 13 := ![1,-1,1,1,1,-1,-1,-1,1,-1,1,1,-1]
def t8559 := AffineClosure.positive t8558 l8558
def l8559 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,-1,1,1,1]
def t8560 := AffineClosure.positive t8559 l8559
def t8561 := AffineClosure.negative t8559 l8559
def t8562 := AffineClosure.negative t8558 l8558
def l8562 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,1,-1,1,-1]
def t8563 := AffineClosure.positive t8562 l8562
def t8564 := AffineClosure.negative t8562 l8562
def t8565 := AffineClosure.negative t8557 l8557
def l8565 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,-1]
def t8566 := AffineClosure.positive t8565 l8565
def l8566 : Linear 13 := ![-1,-1,1,1,1,1,1,-1,1,-1,-1,-1,1]
def t8567 := AffineClosure.positive t8566 l8566
def t8568 := AffineClosure.negative t8566 l8566
def l8568 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,-1,1,1,-1]
def t8569 := AffineClosure.positive t8568 l8568
def l8569 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,-1,-1,1,-1]
def t8570 := AffineClosure.positive t8569 l8569
def t8571 := AffineClosure.negative t8569 l8569
def l8571 : Linear 13 := ![-1,-1,1,1,1,-1,1,-1,1,-1,1,1,1]
def t8572 := AffineClosure.positive t8571 l8571
def t8573 := AffineClosure.negative t8571 l8571
def l8573 : Linear 13 := ![-1,-1,1,1,1,1,1,-1,1,-1,1,-1,1]
def t8574 := AffineClosure.positive t8573 l8573
def t8575 := AffineClosure.negative t8573 l8573
def t8576 := AffineClosure.negative t8568 l8568
def t8577 := AffineClosure.negative t8565 l8565
def l8577 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t8578 := AffineClosure.positive t8577 l8577
def t8579 := AffineClosure.negative t8577 l8577
def l8579 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,-1,1,1,1]
def t8580 := AffineClosure.positive t8579 l8579
def t8581 := AffineClosure.negative t8579 l8579
def l8581 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,1,1,-1]
def t8582 := AffineClosure.positive t8581 l8581
def t8583 := AffineClosure.negative t8581 l8581
def t8584 := AffineClosure.negative t8556 l8556
def l8584 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,1,1,-1,1]
def t8585 := AffineClosure.positive t8584 l8584
def l8585 : Linear 13 := ![-1,-1,-1,1,1,1,1,1,-1,1,-1,-1,1]
def t8586 := AffineClosure.positive t8585 l8585
def l8586 : Linear 13 := ![-1,1,1,-1,-1,1,-1,1,-1,1,-1,-1,1]
def t8587 := AffineClosure.positive t8586 l8586
def t8588 := AffineClosure.negative t8586 l8586
def t8589 := AffineClosure.negative t8585 l8585
def l8589 : Linear 13 := ![-1,-1,1,-1,1,1,-1,1,-1,1,-1,-1,1]
def t8590 := AffineClosure.positive t8589 l8589
def t8591 := AffineClosure.negative t8589 l8589
def t8592 := AffineClosure.negative t8584 l8584
def l8592 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,-1,1,1,-1]
def t8593 := AffineClosure.positive t8592 l8592
def t8594 := AffineClosure.negative t8592 l8592
def l8594 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,-1,1,1,1]
def t8595 := AffineClosure.positive t8594 l8594
def t8596 := AffineClosure.negative t8594 l8594
def l8596 : Linear 13 := ![-1,1,1,1,-1,-1,1,-1,1,-1,1,1,1]
def t8597 := AffineClosure.positive t8596 l8596
def l8597 : Linear 13 := ![-1,1,1,-1,-1,-1,1,-1,1,-1,1,1,1]
def t8598 := AffineClosure.positive t8597 l8597
def t8599 := AffineClosure.negative t8597 l8597
def l8599 : Linear 13 := ![-1,-1,-1,1,1,1,1,1,-1,1,-1,-1,1]
def t8600 := AffineClosure.positive t8599 l8599
def t8601 := AffineClosure.negative t8599 l8599
def t8602 := AffineClosure.negative t8596 l8596
def l8602 : Linear 13 := ![1,1,1,1,-1,-1,1,1,-1,1,1,-1,1]
def t8603 := AffineClosure.positive t8602 l8602
def t8604 := AffineClosure.negative t8602 l8602
def l8604 : Linear 13 := ![1,-1,1,-1,1,-1,1,-1,1,-1,1,1,-1]
def t8605 := AffineClosure.positive t8604 l8604
def t8606 := AffineClosure.negative t8604 l8604
end W113Vega13.C00

namespace W113Vega13.C00.N8555
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8555
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8555.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x202a4,0x110101001112,[.raw 2 0x35ddf57 8 0x131020304012d02]⟩,⟨2,0x1edca,0x110101021110,[.raw 2 0x35ddf57 8 0x133020104012d02]⟩,⟨2,0x38d95,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,28325,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,99551,0x110101010201,[.raw 2 0x35dddfd 12 0x1330131012d06012f020c04]⟩,⟨2,1919,0x1001010201110,[.raw 2 0x1f77f57 14 0x12f020c0401320131012d020a08]⟩,⟨2,61398,0x110101000112,[.raw 2 0x35ddfd7 8 0x13102012d020304]⟩,⟨2,0x19ea3,0x1001010101210,[.raw 2 0x1f77777 12 0x12f020c0401330131012d06]⟩,⟨2,0x1d909,0x120111100,[.raw 2 0x3fdf55f 14 0x133012f012d022408012c020c04]⟩,⟨2,15709,0x1000120111100,[.raw 2 0x1fdf55f 14 0x133012f012d0224020c0a012c02]⟩,⟨2,28649,0x1010201110,[.raw 2 0x3f77f57 14 0x12f0201320131012d020c020a0a]⟩,⟨2,12179,0x11010201110,[.raw 2 0x3d77f57 14 0x12f020a0401320131012d020c08]⟩,⟨2,10178,0x1110121010001,[.raw 2 0x15dddfd 14 0x133012d012c0224020c0a012f02]⟩,⟨2,23835,0x210010000111,[.raw 2 0x3df7fd5 10 0x130020132020c020906]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8555.length) := [(419,0,0),(1316,0,1),(1238,0,2),(1210,0,3),(1271,0,4),(1335,0,5),(962,0,6),(1292,0,7),(1269,0,8),(905,0,9),(1034,0,10),(1279,0,11),(1208,0,12),(768,1,1),(1604,1,2),(1366,1,3),(463,1,4),(1035,1,5),(2176,1,6),(1034,1,7),(1310,1,8),(1004,1,9),(1186,1,10),(1207,1,11),(1283,1,12),(754,2,2),(992,2,3),(600,2,4),(851,2,5),(2145,2,6),(886,2,7),(1046,2,8),(1652,2,9),(1356,2,10),(1349,2,11),(1279,2,12),(0x1fcc2,2,29),(0x3ede8,2,46),(517,3,3),(1468,3,4),(1141,3,5),(1077,3,6),(892,3,7),(908,3,8),(1512,3,9),(1214,3,10),(1393,3,11),(0x2240ce,3,12),(0x1c072,3,14),(0x2ef406,3,45),(0x2d67f7,3,48),(0x49cd03,3,51),(789,4,4),(1533,4,5),(441,4,6),(1636,4,7),(1332,4,8),(1076,4,9),(1235,4,10),(1130,4,11),(1251,4,12),(574,5,5),(904,5,6),(1015,5,7),(982,5,8),(1550,5,9),(1381,5,10),(1322,5,11),(1150,5,12),(999,6,6),(913,6,7),(1193,6,8),(835,6,9),(1004,6,10),(1097,6,11),(1118,6,12),(0xae352,6,29),(419,7,7),(860,7,8),(1898,7,9),(1440,7,10),(1393,7,11),(1104,7,12),(419,8,8),(1900,8,9),(1441,8,10),(1377,8,11),(1163,8,12),(8,9,9),(647,9,10),(491,9,11),(1105,9,12),(400,10,10),(839,10,11),(1138,10,12),(439,11,11),(1121,11,12),(561,12,12),(0x10a1b8,12,14),(40688,12,22),(77613,12,23),(0x28a63,12,26),(0x4e2e7,12,31),(0x62f7a,12,47),(0x3fac41,12,51),(3964,14,39),(1368,14,44),(77003,17,29),(0x4a1cb,17,36),(0x65236,17,46),(1881,18,29),(0x6784f,18,36),(0x20b65,18,46),(4847,20,39),(26352,21,29),(0x54b87,21,36),(0x2a85f,21,46),(59800,21,50),(0x38d78,22,46),(68916,22,50),(0x297f1,22,51),(25241,23,29),(0x88115,24,36),(14444,24,39),(0x8a5b2,24,46),(47112,24,50),(0x248c8,25,29),(0x5b4f4,25,50),(87393,25,51),(109,29,29),(45782,29,45),(0x2464b,29,47),(0x2037a,29,49),(0xe2b47,29,51),(0x18bfe3,32,36),(0x4bbb1,32,46),(0x513c4,33,36),(0xc9ea2,33,46),(0x1c95d,33,50),(0x86a50,36,45),(0x10cfd2,36,49),(0x504428,36,51),(106,39,39),(45189,39,47),(58376,39,49),(11620,39,51),(1140,40,40),(5448,40,45),(0x93e5a,44,48),(0x18a621,44,51),(68491,45,46),(0x27692c,45,50),(17870,46,46),(0xd0263,46,47),(0x127448,47,51),(0x1094c7,48,49),(0x26067,49,51),(0x12dcfd,50,51)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(10032,![1,0,1,1,-1,-4,-3,2,1,1,-3,4,0]),(586,![40,-24,-8,23,-20,-5,15,7,-1,-2,15,-8,0]),(85,![1,-38,-29,-4,32,12,-40,18,7,13,2,-9,0]),(322,![9,3,-12,-12,8,-13,6,-23,-22,40,18,19,0]),(14387,![0,1,2,-3,3,3,1,-4,-3,-3,0,-1,0]),(37679,![2,-4,0,-1,-2,1,3,1,0,0,2,-1,0]),(10,![22,-29,-40,18,37,14,-29,-2,-12,-11,-4,9,0]),(817,![2,1,1,1,-1,-3,1,2,-4,-3,2,3,0]),(1504,![31,23,-4,-40,-3,1,-30,37,-13,6,-14,-36,0])]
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
theorem conclusion : AffineWireTree.Solves t8555 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8555

namespace W113Vega13.C00.N8560
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8560
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8560.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,85380,0x100100211100,[.raw 2 0x37dfd5f 10 0x12b020133020a020606]⟩,⟨2,0x23348,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,54019,0x1001010111200,[.raw 2 0x1f7757f 10 0x1370135012f06013102]⟩,⟨2,20008,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,38370,0x1001010111002,[.raw 2 0x1f7757f 10 0x137012f012d06013102]⟩,⟨2,27673,0x1001010110002,[.raw 2 0x1f775ff 10 0x12d0201370131012f06]⟩,⟨2,0x232e7,0x110101001112,[.raw 2 0x35ddf57 10 0x1370131012f06012d02]⟩,⟨2,9381,0x110101011102,[.raw 2 0x35ddd5f 8 0x136020604013302]⟩,⟨2,0x2aeeb,0x1001010201110,[.raw 2 0x1f77f57 25 0x12f020c0405370a320530052e0a2d0a240220041d04150f13]⟩,⟨2,70363,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,5975,0x210010000111,[.raw 2 0x3df7fd5 10 0x130020132020c020906]⟩,⟨2,0x1e633,0x1000120111100,[.raw 2 0x1fdf55f 12 0x1370135012f022408012c02]⟩,⟨2,2974,0x1110101012001,[.raw 2 0x15dddfd 6 0x13702012f02]⟩,⟨2,97235,0x1110101011002,[.raw 2 0x15ddd7f 23 0x1370205360f3405301e2f052e192d0a24041d06152313]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8560.length) := [(3288,0,0),(6561,0,1),(5790,0,2),(8252,0,3),(6670,0,4),(6164,0,5),(5014,0,6),(7007,0,7),(6074,0,8),(6608,0,9),(6814,0,10),(5934,0,11),(6385,0,12),(2883,1,1),(6427,1,2),(5815,1,3),(5827,1,4),(6375,1,5),(6797,1,6),(6540,1,7),(6377,1,8),(6341,1,9),(6358,1,10),(6449,1,11),(6278,1,12),(0x87808,1,24),(3153,2,2),(6418,2,3),(6824,2,4),(6560,2,5),(6522,2,6),(6381,2,7),(6845,2,8),(6513,2,9),(6276,2,10),(5624,2,11),(6064,2,12),(3125,3,3),(4744,3,4),(5594,3,5),(5394,3,6),(6623,3,7),(4531,3,8),(5929,3,9),(6487,3,10),(8126,3,11),(7052,3,12),(0x46cf08,3,36),(0x28efb5,3,50),(2848,4,4),(6200,4,5),(7618,4,6),(5865,4,7),(6516,4,8),(5990,4,9),(6129,4,10),(7040,4,11),(6202,4,12),(3176,5,5),(6870,5,6),(6039,5,7),(6467,5,8),(6245,5,9),(6169,5,10),(6476,5,11),(6269,5,12),(3695,6,6),(5483,6,7),(7470,6,8),(6302,6,9),(5814,6,10),(5458,6,11),(5955,6,12),(89308,6,29),(0x223f4,6,44),(0x21fc60,6,46),(2828,6,48),(0x5e478,6,52),(3113,7,7),(5279,7,8),(6021,7,9),(6264,7,10),(7265,7,11),(6878,7,12),(3238,8,8),(5870,8,9),(5694,8,10),(6854,8,11),(6390,8,12),(3018,9,9),(6194,9,10),(7036,9,11),(6641,9,12),(3134,10,10),(6879,10,11),(6664,10,12),(0xc2f41,10,23),(0x8b9ff,10,24),(15120,10,39),(0x2cae9,10,51),(2523,11,11),(5985,11,12),(3091,12,12),(0x101c2b,12,24),(0x719d5,12,33),(0x4c4c4c,12,47),(70446,12,54),(0x3b26b1,12,55),(48006,13,47),(7721,13,55),(0x20564,14,48),(28006,16,47),(0x33298,17,36),(0x25f22,21,36),(81613,22,36),(81932,24,32),(0x3f0ee,24,36),(0x1be61,24,46),(0x55c7e,24,47),(0x96a82,24,50),(36237,24,53),(0x67f5d,24,55),(4744,25,55),(4643,29,38),(3153,29,40),(0x1e7b3,29,45),(0x4e941,29,50),(3125,31,39),(0x2c1b6,31,46),(0x4c93b,32,36),(0x5f1f6,32,46),(0x5fb2e,32,50),(0x39cff,32,51),(3229,32,52),(5400,33,39),(46764,33,46),(96597,36,46),(0x48712,36,47),(0x13ca73,36,52),(0x1a902,36,53),(0x1034e7,36,54),(11907,39,47),(9837,39,48),(20720,39,49),(18158,44,44),(0xea187,45,50),(0x6a009,45,55),(0x84178,46,47),(0x1d371,46,52),(0x954c8,46,53),(0x131950,46,54),(0x18fe6a,47,48),(0x4b231,47,55),(0x2873b,48,52),(0x1ae9a2,48,55),(0x19b97,49,52),(0x696bb,50,53),(61704,50,54),(0x5284b,50,55),(0x2572a0,51,53),(0x19524,52,52),(0x1b3d1,53,55),(0x9a28a,55,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(755,![15,-40,-6,-8,-34,-3,28,36,21,19,22,-14,-20]),(0x1afc3,![2,-1,-2,0,1,4,0,-1,-2,-2,0,-2,-1]),(602,![29,-4,-11,39,-18,-12,-40,22,-29,3,13,14,11]),(264,![24,-10,14,-39,-28,-8,13,-15,-23,-16,-9,40,12]),(50008,![1,-1,-4,1,2,-1,2,-1,-1,3,-4,2,-2])]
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
theorem conclusion : AffineWireTree.Solves t8560 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8560

namespace W113Vega13.C00.N8561
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8561
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8561.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,57544,0x1001010111200,[.raw 2 0x1f7757f 8 0x135020304013102]⟩,⟨2,80224,0x110101011201,[.raw 2 0x35ddd7d 10 0x1360206040137020c04]⟩,⟨2,0x35cfa,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,35125,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x18e5b,0x1000120111100,[.raw 2 0x1fdf55f 10 0x1350224020306012c02]⟩,⟨2,17941,0x110101000112,[.raw 2 0x35ddfd7 8 0x13102012d020304]⟩,⟨2,0x257b1,0x110101001112,[.raw 2 0x35ddf57 8 0x131020304012d02]⟩,⟨2,62347,0x1001010200110,[.raw 2 0x1f77fd7 12 0x137020c040132020a020006]⟩,⟨2,51043,0x1001010201110,[.raw 2 0x1f77f57 14 0x12f020c0401320131012d020a08]⟩,⟨2,64811,0x1010200110,[.raw 2 0x3f77fd7 12 0x137020132020c020a020008]⟩,⟨2,53783,0x1001010111002,[.raw 2 0x1f7757f 8 0x12d020304013102]⟩,⟨2,12222,0x210010000111,[.raw 2 0x3df7fd5 10 0x130020132020c020906]⟩,⟨2,40880,0x1001010100210,[.raw 2 0x1f777f7 10 0x137020c040136020604]⟩,⟨2,40450,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,7719,0x1110101011201,[.raw 2 0x15ddd7d 10 0x136020c020606013702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8561.length) := [(5159,0,0),(10883,0,1),(12415,0,2),(11450,0,3),(10183,0,4),(12158,0,5),(11592,0,6),(11563,0,7),(12308,0,8),(10660,0,9),(11988,0,10),(11427,0,11),(11439,0,12),(5491,1,1),(12315,1,2),(11440,1,3),(10939,1,4),(12080,1,5),(12077,1,6),(10217,1,7),(11890,1,8),(10132,1,9),(11413,1,10),(12186,1,11),(11271,1,12),(6356,2,2),(11455,2,3),(9922,2,4),(10453,2,5),(10145,2,6),(11966,2,7),(10690,2,8),(11002,2,9),(11364,2,10),(11876,2,11),(11330,2,12),(5700,3,3),(11397,3,4),(11352,3,5),(11392,3,6),(11403,3,7),(11409,3,8),(11393,3,9),(11411,3,10),(11409,3,11),(0x225a66,3,12),(0x487e5,3,13),(0x15e2e8,3,15),(0x1f3fd,3,17),(0x3733d,3,22),(53744,3,28),(78794,3,32),(4124,3,38),(0x145de4,3,46),(90947,3,53),(0xae9fd,3,54),(7091,4,4),(12989,4,5),(12263,4,6),(9798,4,7),(11875,4,8),(11767,4,9),(10300,4,10),(10520,4,11),(11491,4,12),(5688,5,5),(10408,5,6),(11137,5,7),(10259,5,8),(12143,5,9),(10271,5,10),(10933,5,11),(11472,5,12),(6067,6,6),(11975,6,7),(11436,6,8),(12786,6,9),(11146,6,10),(10959,6,11),(11481,6,12),(0x4f599e,6,36),(31089,6,40),(0xaedd0,6,46),(0x5853a,6,50),(6087,7,7),(11694,7,8),(10830,7,9),(12972,7,10),(12420,7,11),(11382,7,12),(5589,8,8),(12215,8,9),(11695,8,10),(11406,8,11),(11414,8,12),(5474,9,9),(12221,9,10),(11804,9,11),(11368,9,12),(6141,10,10),(11245,10,11),(11486,10,12),(0xf0cd2,10,24),(72536,10,38),(3768,10,40),(0xf6e22,10,52),(5425,11,11),(11466,11,12),(5703,12,12),(0x58227,12,13),(0x32c62,12,16),(8472,12,20),(0x66d09,12,24),(0x90365,12,33),(89670,12,48),(0x2cb8e8,12,53),(0xa180a,12,54),(2897,14,39),(0x51e20,17,36),(11049,20,24),(3183,20,52),(0x5bc99,21,36),(0x4ab67,22,46),(98522,23,32),(47283,23,50),(7553,24,29),(11754,24,36),(12651,24,39),(0xa89ce,24,50),(0x261e2,24,51),(18321,29,38),(957,29,39),(0x1edd0,29,50),(0x7511a,32,36),(5465,32,40),(0x8e477,32,46),(0x2dd37,33,46),(30796,33,50),(0x11bf45,36,46),(0x8563f,36,52),(0xb04aa,36,53),(0x25dc10,36,54),(43344,38,51),(421,39,52),(13063,39,54),(0x56c24,46,47),(0xcdf53,46,52),(0x16e071,46,53),(7228,50,50),(7945,50,52),(0x815b7,50,53),(0x70740,50,54),(0xadc25,51,53),(0x24070,51,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(6277,![3,-4,0,0,-3,1,3,2,-1,-2,1,0,0]),(19316,![1,-1,-1,0,4,4,0,-3,-2,-2,0,-2,0]),(809,![6,6,-12,0,10,-15,40,-24,3,1,-5,18,0]),(0x28e4e,![3,-4,-4,0,4,2,-1,-1,0,0,0,-1,0]),(100,![23,30,-11,0,11,-28,-28,-5,-40,5,3,26,0]),(270,![13,-11,15,0,-17,7,-40,7,7,-8,31,-10,0]),(431,![14,-24,-3,0,-35,-22,17,40,-2,8,39,16,0]),(105,![6,18,40,0,-40,2,-33,6,-22,-23,-15,11,0]),(296,![30,38,-18,0,17,-29,-33,36,-26,40,-7,-36,0]),(1966,![9,14,27,0,-40,-31,1,14,16,-5,18,10,-1]),(1052,![40,-30,-23,0,12,-23,38,-15,-18,-2,29,40,-2]),(5,![38,28,-20,0,10,-40,-24,18,-21,37,-39,-3,4])]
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
theorem conclusion : AffineWireTree.Solves t8561 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8561

namespace W113Vega13.C00.N8563
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8563
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8563.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x248a984160ff0d2341f6,0x1001010111200,[.raw 2 0x1f7757f 8 0x135020304013102]⟩,⟨2,0x2467f52348060c6fe86c,0x1001010120100,[.raw 2 0x1f777df 10 0x1350201370224020a06]⟩,⟨2,0x2b2b150a2e97c8701e38,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0xda348c2e309aeddf2f8,0x1001010201110,[.raw 2 0x1f77f57 14 0x12f020c0401320131012d020a08]⟩,⟨2,0x7acdd39d1d3516be1c,0x1011010201110,[.raw 2 0x1d77f57 14 0x12f020c020a0601320131012d06]⟩,⟨2,0xe6bc8a88c2991d8a5b6,0x110100211100,[.raw 2 0x35dfd5f 10 0x12e0204040136020004]⟩,⟨2,0x106a1b0043527a2df66a,0x110101000112,[.raw 2 0x35ddfd7 8 0x13102012d020304]⟩,⟨2,0x238a1b5c596583d7cf96,0x110101001112,[.raw 2 0x35ddf57 8 0x131020304012d02]⟩,⟨2,0x11fe980c24a593d62a0c,0x201001011011,[.raw 2 0x3f7dd75 17 0x1370201350130012e01250224020c020d]⟩,⟨2,0x26317e46e2fd72a9da8,0x101001021011,[.raw 2 0x377df75 10 0x1370201350224020a06]⟩,⟨2,0x26478eefcbbed481445,0x1011010200111,[.raw 2 0x1d77fd5 27 0x3c35053332310530052e02290a24041d2e1604150a0c7d17013202]⟩,⟨2,0xa49f93f2fdfbd409d19,0x11010200111,[.raw 2 0x3d77fd5 14 0x131012f012d020a080132020c04]⟩,⟨2,0xbe9293ea6bedceb9ba4,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,0x2101ae93c0662c1f8d6,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x152b4144cd2d00e4fda,0x100101210001,[.raw 2 0x37dddfd 14 0x1320131012d06012f020c020a06]⟩,⟨2,0x126518042bbdd3aab3e0,0x111021000011,[.raw 2 0x357dff5 10 0x12c0201350224020306]⟩,⟨2,0x1ba9cb39266d5092c22,0x110100211101,[.raw 2 0x35dfd5d 21 0x372e502d192b012a2a210a1c0a160a0f6911013602]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8563.length) := [(0x301d200ea03a9b3ca586,3,53),(0x56c0e79a1d575105bba8,6,29),(0x1124fd83778623699a88,10,14),(0x57b2d994ee14e3cfa094,10,23),(0x52ffa9b9d80ca3b3f518,10,29),(0x5aa81bc394826b4ad436,10,55),(0x6bd47a3cb06602fee600,12,15),(0x216378dc90e7cc122216,12,17),(0x19520dfff60ac2bc548a,12,22),(0x64518155adb7ed9281c,12,24),(0x3a38ced6bc526351a43e,12,26),(0x1687fc74f934a0a5ebd6,12,31),(0x12a976d6c89e994cbc15a,12,33),(0x96ebf927f19ffbbbc50,12,38),(0x114bd59b04d19805756,12,39),(0x93d665d39b7a2b626b6,12,40),(0x680dc292d88823030ec,14,14),(0xed924d73e68e8001860,14,20),(0x3c80d8a8750d54c042c4,14,36),(0x4d329a86a86b0cc50e7a,14,48),(0x33fec4ee96e4bab8941e,14,49),(0x34231551cfc7e4e767c6,14,54),(0xc97480aa3a9f5ce0598,16,46),(0x39db84b38db014a21350,17,36),(0x268a6344ff147d5f1e34,20,53),(0xee222ced7286770736b8,21,36),(0xd1b011770c00733f9d2,21,48),(0xc8c46f7aa8b02b63fb4,21,51),(0x3dd4801e53f4b816dab2,21,54),(0x157a7ea1c432cfccf170,22,36),(0xafe863137023732f056,22,45),(0x3ac3b0642935005a481e,22,46),(0x46b9aa40b2765d876c54,22,48),(0x1ee66d73086153ebfd0,22,51),(0x1a09698f2c9848c226c,22,53),(0x422517b4f946ea60fbae,22,54),(0xe375e576bdb5a54a238,23,29),(0x4ada122f877c8f6aa8b6,24,46),(0x840a14b9d14075218c,24,47),(0x15bb628904be98ae6efc,24,48),(0xa1d45cbbbd21cf4c6ac,24,53),(0x789e41ace987e067b46e,24,54),(0x98f827d571153cc700,25,29),(0x21d366f5229f3fe96824,26,46),(0x1f51fec25d68a33c7120,28,54),(0x8302c4ab364c33f12e0,29,29),(0xa46c5d543644a6b2784,29,32),(0x24e100dbe0aae724ef64,29,45),(0x3c8db9f2ee88ee36c180,29,54),(0x36f64c5dab013b14ba18,29,55),(0x60c67a386a94e51c19a2,31,46),(0x8b9266f77f96664d66,32,40),(0x9e2b7caff3643497e51e,32,45),(0xbc509fa16479044badae,32,46),(0x5927016b1c48dd58ba2c,32,54),(0xd6e797ba46db03587a24,33,46),(0x2219615ce5f1b02831ef8,36,46),(0x12221e17a10da83bcbc4,36,55),(0xe956a2b7dda6974a78a9,45,45),(0xa6792a411e1d8e9a4ca5,45,55),(0x8e0ce5929cf1fef7dde8,46,52),(0xd5a0ce344968575370cd,46,53),(0x1885c5710749ee79f81f,46,54),(0x42b623879d4d93846355,47,53),(0x1caec0acc74accf34a00,49,52),(0xb2b391c15b221f5d0a6f,51,53),(0x45a7a84404ac9298cbe7,52,52),(0xc3f69e84a7eeffd4fcc8,52,54),(0x9f012431e3e360de8ca8,53,54),(0x932c3c903712b1811e47,54,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x7291e8da84378921b6c,![2,0,-2,-1,-2,2,0,0,4,1,1,-3,0]),(0x1a4e271db03094a05f60,![0,2,0,1,3,2,-1,-4,-3,-1,0,0,0]),(0x408ce215b058c14d78,![6,25,40,-8,-12,-2,-1,9,6,-21,0,-29,0]),(0x1c6daee20e7db441f4,![6,-5,-9,27,-14,27,-40,30,-22,29,18,-34,0])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 4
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
theorem conclusion : AffineWireTree.Solves t8563 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8563

namespace W113Vega13.C00.N8564
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8564
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8564.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x18bd727bb05d8fadb524,0x1010210101100,[.raw 2 0x1df775f 25 0x1370203040a340532052f052d061d0218020d0a0c0a030f13]⟩,⟨2,0x10b6de871e678eb930ba,0x1010210100100,[.raw 2 0x1df77df 23 0x137020a340532052f052d061d0218020d0a0c28030f13]⟩,⟨2,0x146135448acca919705ce,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x16e07533a3174455206,0x100100211100,[.raw 2 0x37dfd5f 10 0x12b020136020a020006]⟩,⟨2,0xea347fccc284c27a9836,0x1001010110200,[.raw 2 0x1f775ff 8 0x135020131020304]⟩,⟨2,0xa5a94a83ac59487c737c,0x1001010201110,[.raw 2 0x1f77f57 14 0x12f020c0401320131012d020a08]⟩,⟨2,0xc41325ae5e64db05e3cc,0x110101001112,[.raw 2 0x35ddf57 8 0x131020304012d02]⟩,⟨2,0x8ab10de6c35f64f3eab6,0x1011010200111,[.raw 2 0x1d77fd5 26 0x373737353730012a201d0a1a4c16201516130a0f028e15013202]⟩,⟨2,0x16a5c13c891547f05128,0x1000120110100,[.raw 2 0x1fdf5df 10 0x135022404012c020304]⟩,⟨2,0x49e4840ad255899285c2,0x1000120111100,[.raw 2 0x1fdf55f 10 0x1350224020306012c02]⟩,⟨2,0x9f34a1b6d05ce139e690,0x101201010011,[.raw 2 0x377ddf5 25 0xa340532052f052d061d0218020d0a0c0a030f130137020304]⟩,⟨2,0x120bc463c2983f444dc0,0x110100211101,[.raw 2 0x35dfd5d 21 0x372e502d192b012a2a210a1c0a160a0f6911013602]⟩,⟨2,0x8bd5f05c49d3c35e8bc,0x110101210001,[.raw 2 0x35dddfd 14 0x1320131012d020a08012f020c04]⟩,⟨2,0x12ec9e55aa161d94e02a,0x101001210011,[.raw 2 0x377ddf5 23 0x534052f052b1423041d02190212020d0f110137020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8564.length) := [(0x2241bcc949d134faf4338,1,53),(0x5833b0a9e3471e6d3d6c,3,25),(0x6bcf3d2f89efef0381c8,3,41),(0x9f93e83bec9fe508bb32,3,42),(0x32661aba352be628c759c,3,48),(0x200bb7afad119ee4e659e,3,52),(0x2149363ca5f743cfe604,3,55),(0x59eb145a4ef3ee0aec38,6,29),(0x30a9eb5d422e97549d5d8,6,36),(0x310a848fc7ac1a2603f08,12,13),(0x30035b38ea133563dbd28,12,14),(0x5e1837c5a131f7a0ed7a4,12,24),(0xdcf1ca4373f743db3dec,12,26),(0xc1844c022058cef32a60,12,31),(0x396f438ccd69a1067a5d8,12,33),(0x46467eb2e1bd8ff51c84e,12,48),(0x3022368fdb949647bdc8e,12,52),(0x9ab83d5ffa88a4c7b1abe,12,53),(0x5814ab8ac2155ad8e5c0,14,29),(0xaf04d032647e345ead5c,14,33),(0x76b65ff52f78711e528,14,36),(0x1666477b7ca9ddf7652c6,14,48),(0xf032db9afa8ac1fd411c,14,54),(0x16e0df511568343ef48cc,17,36),(0x2864219cb43b80120a51a,17,50),(0x10414cc4fceb5318c1dc,18,45),(0x1a2630692b25076f1c14,21,29),(0x246fefc47ce2acb31aa24,21,36),(0x811c935ef7a2c9570fa,21,50),(0xd5b6ee30d83d9c7ebe1e,22,48),(0x812929de6505982da1b2,22,51),(0xa4c8d8cfb7aea21141fc,22,52),(0x1901188c1f18eb6820306,22,54),(0x2e2cc5ae23b8d0bbc8bc,24,33),(0xb8bae92d919d804bc168,24,35),(0x1625d0f38fb5a9a6383b6,24,46),(0x4c238d729b8b4fe9fc6,24,48),(0xda4c7679db710c86daec,24,50),(0xef3e7bd55fe89785886c,29,29),(0x4b7d4f25a705b727ed274,29,45),(0x206c85427dd3befb118e,29,47),(0x1813830494fbb9370adf0,29,52),(0x25afd3e9a6e04bba7eb92,29,53),(0x21368b464ce30a983b9a6,29,54),(0x325863dad9a56dc430fa,31,46),(0x96f9dad0f726186c15f2,31,55),(0x32c98c961119fcca29822,32,45),(0x38f208aedc1539c72fa6,32,46),(0xe4c0fe63baa22dc4f3aa,32,50),(0x18a01258de7edc3e1db96,32,55),(0x525d731c0cf1bb5505976,33,46),(0x1196befdda2599182842c,33,52),(0x3816ce8cda027a565d50,33,54),(0x6f2c05c1cd3c834800ec8,36,52),(0x2badc217d7b029612519,38,55),(0x1ce12847d04f94a7babc,39,52),(0xe4ead8166e221abb9a,40,55),(0x3fa0e993036b42dd12598,43,53),(0x2e343dc5965a72ba4ddfe,45,45),(0x9bdb7d2e104167051087,45,54),(0x239dfc365c66013769309,46,47),(0xb8793daae6a34e9c8e41,46,48),(0x3516d7aa13dc9ce131d6c,46,52),(0x1e50196fe71f7414cd001,46,53),(0x132cf57912bd99a80d604,46,54),(0x310591f77dbcc9422ef80,46,55),(0x2a20b1e581a545e5b2578,48,52),(0x1f812788a379bfe28a934,49,52),(0x2656b91f2970787b44ea2,51,52),(0xabffaa71f53f0dab385e4,51,53),(0x34d7ce95255b2fb48faa,52,52),(0x6638c1e98bca8f8d9ac05,52,54),(0x7c493112acb4e01672b58,53,54),(0x1b034bc8f95a4245863a4,55,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x5d5be461b3d44ee238c8,![4,2,-1,0,-1,-2,1,-1,-1,0,0,2,3]),(0x102be0cb66d6ea57570,![4,33,12,0,26,19,-23,-40,-8,1,-1,-21,1]),(0xf21fcaf2dd05b6116c,![40,-39,-20,0,12,28,-24,-5,-8,-35,-9,14,0])]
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
theorem conclusion : AffineWireTree.Solves t8564 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8564

namespace W113Vega13.C00.N8567
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8567
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8567.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x6abae63e09ee0aad498,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x1d1d421ffd35b72df1a,0x101001010021,[.raw 2 0x377ddfd 12 0x13602012f0224020c020a08]⟩,⟨2,0x51340d97e7377e42cc6,0x201001010011,[.raw 2 0x3f7ddf5 24 0x1360232374b30322e0428012714181e100a0e320c019613]⟩,⟨2,0x323fbd3358b179c09a,0x1010110101120,[.raw 2 0x1dd775f 12 0x12f0224020c020a08013602]⟩,⟨2,0xe85d8aec61ec76082a,0x1001010110002,[.raw 2 0x1f775ff 29 0x12d020f3728350f34052f0f2e0e21021f021c021b041806160a0e5019]⟩,⟨2,0x1a5de85f161366fac4,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x2b1f22c524a87744572,0x1001010101120,[.raw 2 0x1f7775f 12 0x12f020c0401360224020a06]⟩,⟨2,0x1240f6677e22716134c,0x110101010021,[.raw 2 0x35dddfd 12 0x1360224020a06012f020c04]⟩,⟨2,0x14b385d44ba7ec72a90,0x110101201110,[.raw 2 0x35ddf57 30 0x19374b365f35193405332d2f012744201c1514140813261001d719012d02]⟩,⟨2,0x2ea8ff6f107ad14aac2,0x110101001112,[.raw 2 0x35ddf57 29 0xf3728350f34052f0f2e0e21021f021c021b041806160a0e5019012d02]⟩,⟨2,0xea9044059f1e6c8086,0x1001010210001,[.raw 2 0x1f77dfd 30 0x12d0219374b365f35193405332d2f012744201c1514140813261001d719]⟩,⟨2,0x20161115cc1dafbd13c,0x210010000111,[.raw 2 0x3df7fd5 29 0x1300219377d364b32192e0228012702260a181e14141201c80c01af17]⟩,⟨2,0x9331e64b0f1176d4ac,0x110010000112,[.raw 2 0x35f7fd7 12 0x1300201370135012d020908]⟩,⟨2,0xc37a9bed8d77333962,0x111010200011,[.raw 2 0x3577ff5 30 0x1e13301e13001e12f01e12e082902283223141d461c500d03c215013702]⟩,⟨2,0xd1b10cfdad6901d02,0x1101001010021,[.raw 2 0x177ddfd 12 0x136020c04012f0224020a06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8567.length) := [(0x43aa2bff2d9c73956b8,3,15),(0x16d8e9308188dfb9cb0,3,16),(0x3d664c1ccf16daf1a28,3,18),(0xcfeb0aa3a876252bba8,3,26),(0x198aaa9a5fd7a2d312c,3,40),(0xa72caf87bc06caca9c,4,40),(0x5dc15ac3ba14df8fc0,10,23),(0x2a5de0ef2edb5a39154,10,40),(0x93c7d3862f7f16c2d6,10,42),(0x5764042610a5b1aed88,12,14),(0x90317286b59d4f32674,13,14),(0x73a9afff2ba38d8ba0,13,24),(0xf005f3d253f4291972,13,53),(0x203e4bdbad8dd21e300,14,20),(0x1f9e838190187ee95b8,14,24),(0x7372bfea1b01a1bf13c,14,36),(0x3f52894c59fc977da,14,39),(0x1c61a714324c4175ef6,14,48),(0x1185b36684c878ae91c6,14,53),(0x6fa3082378d1258b986,15,55),(0x812bc79e64ae05b358a,16,46),(0x9c969769ed18f152432,16,48),(0x249d7cb29f737ca8310,16,53),(0x466d5b82d3322c3a5f2,16,55),(0x4313d8ee6b1b6e67382,18,54),(0xedf818a5f64a6a5640,18,55),(0xbf176b44193ffa8e60,19,46),(0x282720e7a2c8ac68e6,20,39),(0x3563660a9779ab44a6e,20,44),(0x4313d8ee6b1b6e67382,20,52),(0x5c958348621a9aa1e44,20,53),(0x2fb51c3ea869d933da8,21,24),(0x1eadf5d269e279e04ac,21,29),(0x98064c1819bfdcb600e,21,47),(0x10f3192960a6061b078,22,24),(0x126d8f653d17d1b5af0,23,29),(0x5e421df9a4a4653ae6,24,40),(0x173bb9a2127cfc90f44,24,44),(0xb072e7c470170c5718,24,53),(0xbe4f79819a331508dea,25,45),(0x2a9baaa7c98e653db5a,25,46),(0x2b76f92ed774af46f58,26,45),(0xc618a063a1068ce55d0,26,46),(0x3e59e2cf1eacf79943c,26,53),(0x35ee44a947297b896e,28,55),(0x445b05fe469ae4d2ab4,29,29),(0x4fa7a5d737050c448c,29,38),(0x3ee1edb1ce088dde2e,29,39),(0x386f35a01c018131f12,29,44),(0xf6b5ec0d7957da8c94,29,50),(0x3536accbd8df694edd0,29,52),(0x6cb58f17c6b0f9a188,31,31),(0x34ab8c5bb5850456750,31,36),(0x80927586e624210ac18,31,48),(0x32c2bdc87c444aa3684,31,53),(0x5325744c49efde7601a,32,45),(0x6136ba80455f156ee42,32,46),(0x287f7cefd4d1114c7a4,32,50),(0x75e24efba23d572092,32,52),(0x2fdba2ef637cf4aa65a,33,53),(0x900c9fbcad83e057cf0,33,55),(0xcb82a66e49e5275cc6,36,38),(0x2b5d8858fa59575a810,36,40),(0x4e738d94755e8216e1,38,47),(0x6f3d7366bed2e2d7e1,38,48),(0xd6ada6e2fd065c663f,38,53),(0xb6827e6215d8eacf4c,39,47),(0x5c4a5d280defba670f,39,48),(0x1182d4c529e74899c,39,53),(0x246db05da22f69a1baf,39,55),(0x13bd0646065c49b3e2,40,48),(0x4b532424fd31270860,40,55),(0x49a6f329959f79db4,41,47),(0x274f489013812f3b16,41,55),(0x1d4ac92a7fb18321c4,42,47),(0xf30ae6a1ad0e1b4968,42,48),(0x1a32dd968e31781bdc5,42,55)]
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
theorem conclusion : AffineWireTree.Solves t8567 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8567

namespace W113Vega13.C00.N8570
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8570
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8570.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x5357b8a38,0x110101011102,[.raw 2 0x35ddd5f 8 0x138020204013302]⟩,⟨2,0x2e2bf8698,0x201001010011,[.raw 2 0x3f7ddf5 30 0x13602323919333230322e0128042632240a180a160a151e10640c019619]⟩,⟨2,0x66f743568,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x1031d26b8,0x110100211100,[.raw 2 0x35dfd5f 10 0x12e0204040133020604]⟩,⟨2,0x3b860098,0x100101012001,[.raw 2 0x37dddfd 10 0x13902012f020c020a06]⟩,⟨2,0x3b860098,0x1210110101100,[.raw 2 0x1dd775f 30 0x323919333230322e0128042632240a180a160a151e10640c019619013602]⟩,⟨2,0xa63b0618,0x1001010101120,[.raw 2 0x1f7775f 12 0x12f020c0401360224020a06]⟩,⟨2,0x4a516a90,0x1010101120,[.raw 2 0x3f7775f 12 0x12f0201360224020c020a08]⟩,⟨2,0x460569b40,0x1001010102110,[.raw 2 0x1f777d7 8 0x12f020c04013802]⟩,⟨2,0x61d28168,0x110101011002,[.raw 2 0x35ddd7f 23 0x13802053605340a330530052b0418021604150a0c1413]⟩,⟨2,0x13fa83398,0x100101011002,[.raw 2 0x37ddd7f 19 0x1390205300a22021d0218021604150a0c0f0f]⟩,⟨2,0x1056f9630,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x8618aed0,0x1001010110002,[.raw 2 0x1f775ff 19 0x12d020a3505340221022002180216020e0f0f]⟩,⟨2,0xf63d5a80,0x1001010100112,[.raw 2 0x1f777d7 23 0x53605340a330530052b0418021604150a0c1413013802]⟩,⟨2,0x16515d8d8,0x1001011210011,[.raw 2 0x1f75df5 22 0x12a01290128012701261421141a461901af11012e02]⟩,⟨2,0xfbf0bad0,0x1210010000111,[.raw 2 0x1df7fd5 10 0x130020c040132020904]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8570.length) := [(0x702755130,3,3),(0x7fe982320,3,22),(0xbd6c869be,3,48),(0xa892561dd8,4,57),(0x2bf6ca5e0,6,21),(0x162c8ef020,6,29),(0x52d7ec7c30,6,36),(0x203dfc8e8,6,38),(0x5db99058,6,39),(0xcfc5e6bf0,6,49),(0x7a3827170,6,52),(0x1b035ba40,10,22),(0x35260e00,10,23),(0x2cd7cfc98,10,45),(0x1145970468,10,57),(0x5393f3ac0,12,14),(0x14fe5cb670,12,15),(0x4104d3320,12,22),(0xc250925a0,12,26),(0xe33fb2390,12,33),(0xd0f58310,12,38),(0x6a2999d20,12,43),(0x294f1e83b8,12,48),(0x4862213220,12,57),(0xeb20e400,13,13),(0x5196572a0,13,20),(0x103500330,13,29),(0x56b01070,13,39),(0x68180b5d8,13,55),(0x103887e40,14,14),(0xf6a9e7770,14,36),(0x8e84ac700,16,24),(0x10a6c3b02,16,48),(0x16003940,19,24),(0x16d8b33a0,20,24),(0x71dcfcf0,20,33),(0x3b5c459b0,20,54),(0x1383af5f0,21,32),(0x24b01c780,21,36),(0x2481f97e0,22,32),(0xc13bc3cd8,22,48),(0xfda65100,23,24),(0x57436da0,24,26),(0x4e065aae0,24,28),(0xb46c6470,24,29),(0x1a71a6ad0,24,31),(0x2355a8e30,24,43),(0x422780098,24,47),(0x48be90e0,24,51),(0x8cae63b60,24,53),(0x15512c220,24,55),(0x104ea67558,25,45),(0x193deee52,31,48),(0x1db40a4890,32,36),(0x150f72b310,32,45),(0x198aad9e10,32,46),(0xad5e35370,32,47),(0x6151715b8,32,57),(0x9f89bcdd0,33,36),(0x1259286c0,33,39),(0x18f6351d8,33,52),(0x19315c860,33,53),(0x18722a5406,36,48),(0x63e9a5a3,38,48),(0x2e80b076c,46,47),(0x75745299c,46,48),(0x93cbf1b58,47,54),(0x10b5e1ee0f,48,48),(0x549d9d043,48,53),(0xb61c9c405,48,56),(0x1b69556890,48,57),(0xfccf3399c,54,54),(0x19e5170710,56,56),(0x1fb72e94fc,56,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 59
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t8570 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8570

namespace W113Vega13.C00.N8572
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8572
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8572.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 26 → CachedRows.Data := ![⟨2,0xd2991d853f2aa8bacf6a08,0x110101012001,[.raw 2 0x35dddfd 8 0x13802012f020c04]⟩,⟨2,0x1b2b00d8cd1f7b39e40438,0x110101011002,[.raw 2 0x35ddd7f 25 0x1380205390a340a33052d052b021a021802160215020e1915]⟩,⟨2,0x243cebd758bf102f2e6a334,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x13ce12cebd99c907d15e60c,0x110101001112,[.raw 2 0x35ddf57 25 0xa3a1e380f352834052f01270c210220021b10165515012d02]⟩,⟨2,0x1040712f068a732958deb2c,0x110101201110,[.raw 2 0x35ddf57 30 0x2d3950352334232f02270a2134200e190a160a1304110e1001a519012d02]⟩,⟨2,0x157a83161556693b8a73884,0x110100211100,[.raw 2 0x35dfd5f 10 0x12e0204040133020604]⟩,⟨2,0xe7765704900a73905088d8,0x110101010021,[.raw 2 0x35dddfd 14 0x13901380136022408012f020c04]⟩,⟨2,0x1bb63cc0e49dd3dcd10536a,0x201001010011,[.raw 2 0x3f7ddf5 33 0x13602193232304b2e322d0128012703263224141f0a180a16141001c80c01af1b]⟩,⟨2,0x373174d3b53d1b22a76f58,0x1000120111100,[.raw 2 0x1fdf55f 12 0x13a012f012d022408012c02]⟩,⟨2,0x9637ce5f13a41088f31cc6,0x110101000112,[.raw 2 0x35ddfd7 8 0x13102012d020304]⟩,⟨2,0x3e204c618aac4852ce9446,0x111001020011,[.raw 2 0x357dff5 16 0x1390138013606013a012f012d022408]⟩,⟨2,0x17bc0d3f36b551bb88078b8,0x111021000011,[.raw 2 0x357dff5 12 0x12c02013a012f012d022408]⟩,⟨2,0x12631ee22830e695cf5d00a,0x1001010210001,[.raw 2 0x1f77dfd 30 0x12d022d3950352334232f02270a2134200e190a160a1304110e1001a519]⟩,⟨2,0xa14741cc87415caa9e7d4,0x1001010101120,[.raw 2 0x1f7775f 14 0x12f020c04013901380136022408]⟩,⟨2,0x3bbd92141d1dc9593b2f02,0x1001010120110,[.raw 2 0x1f777d7 16 0x13a01390136012f012d02240c013802]⟩,⟨2,0x9109474dd544ad3e8b4eb4,0x1001210100110,[.raw 2 0x1f777d7 26 0x4b390a364134323302274624101d06192e180610018c15013802]⟩,⟨2,0x33788a6eb515d9ac6b0d00,0x1021010100110,[.raw 2 0x1f777d7 6 0x13902013802]⟩,⟨2,0x5e8b533b81092c07c6a666,0x1001010121100,[.raw 2 0x1f7775f 16 0x13a012f012d06013901380136022408]⟩,⟨2,0xfd033e78621a0048e1e64c,0x210010000111,[.raw 2 0x3df7fd5 10 0x130020132020c020906]⟩,⟨2,0x59f12d0651cd7dbc07bc64,0x100101210001,[.raw 2 0x37dddfd 12 0x1320131012d060139020304]⟩,⟨2,0x62ae9b07c2f9c0f87141b4,0x1010101120,[.raw 2 0x3f7775f 14 0x12f020139013801360224020c0a]⟩,⟨2,0x285fa4cc10466044cd5c14,0x1010101210,[.raw 2 0x3f77777 10 0x12f02013a0131012d06]⟩,⟨2,0x1f733c813a8a6c2bf680e,0x110101200110,[.raw 2 0x35ddfd7 12 0x1390132013106012d020304]⟩,⟨2,0x89942d83a41144de234040,0x1011010200111,[.raw 2 0x1d77fd5 17 0x1e3905311e2d012a0a210c163c0d013202]⟩,⟨2,0x197057966ae9b30a3bd6f0,0x1011010200011,[.raw 2 0x1d77ff5 25 0x1390135012d06053a1e341e32052f052d01260c200a1a3c11]⟩,⟨2,0x3ba8395dd056bf676b7a60,0x1010102011,[.raw 2 0x3f777f5 10 0x135012f012d06013a02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8572.length) := [(0x870037ddbf64f6534f6bf6c,6,29),(0x889989ce384384dbb9e8a2,6,42),(0x1799b835c73f70015af4aa8,13,14),(0x19991cea102185fea5712a4,13,52),(0x2f9adfffa231bfae3c9b186,13,54),(0x35167e0baccc7089aeda2e,14,48),(0x28bfdec6e9cdb37f752d5d0,14,53),(0x1bf35b5dcdbf57ae4ba1efe,14,58),(0x288eb25a848e520f3032b5a,15,46),(0x17d68a3947d66a9281185f8,16,47),(0x3f00b05e3a20b4f36975872,16,48),(0x99cd6a4ee2edccbce51d35c,16,58),(0x290764e1836b582df27197a,17,54),(0xe561f6c0681adac1a0b324,18,47),(0x212640f7dce884c63195288,18,58),(0x683b4c892d73485299c1b8,19,50),(0x14cd758ca98c46357696a8,19,54),(0x7c833e10ffc23d01479f6,20,39),(0x30c1a9bc6b06a3860f29dbc,21,36),(0x275369bb463c90d0eca09a,21,39),(0x31ef538acf87ebbde593ae,22,47),(0x3b3b65565f1be6a2faf4e80,22,48),(0x38c0b628435023165f2518,23,24),(0x16c0cbe5ceadb5a2b98cef8,23,57),(0x1d198cdcb4c3b61dc2e408,24,24),(0x2a36a64a2fce68836c1c3c,24,25),(0x453ac30b1c6cfbf96c49a,24,38),(0xf791df90d8d1362a191b2,24,40),(0x12d4bd81e3e239c9b76dae,25,38),(0x17a70214be3e117eeb0c5a,25,40),(0x1a36cc7c24f191c75247cf6,25,45),(0xf059df24b574ea6565e3de,25,46),(0x24f302050acf208b75d2f22,26,46),(0xae7c022ea98c3fb775d284,26,47),(0x424c32ebec83fe2c2fcf0f4,26,51),(0x617cfcde99426ecfb3d9f8,27,58),(0xd979dfdf5d5e91e473f8a8,29,29),(0x413fb0bc303cab49b872ae,29,39),(0x1e8d1c2babb43337d41c9c0,29,52),(0x41bb33d802b4329c5a07f2e,31,48),(0x45ed2fb1377fcc5f705b74,31,53),(0x2527a6d7a2977c7faed23c,32,32),(0x31fa6d7aac6b5f5a4e7984,32,36),(0x47449a1d8c3ef4c9e3b608e,32,46),(0x1dc36adb62edb4c9e4b70fe,32,50),(0x16615a99af7f813388344fe,32,52),(0x4eb5b8b799b44191a91b4ec,33,53),(0x28ff776dfedb93e3fb5b918,33,58),(0x14f9dc83f367c5af2329100,36,38),(0xf17f692a7f09ed205d35e0,36,42),(0x770db0c5073c1a1f0e1f10,38,53),(0xfc6b861fa0e10e19538e61,39,47),(0x493499bce658e0113bed1d,39,52),(0x63ba467e3a8a07f2afb224,39,57),(0x82b08e448a672c7201f4b9,39,58),(0x70217efe8e14dcd65b3aa,40,45),(0x2887bd54f8913e8d9cf825,40,47),(0xd5dfd2067c9fb23b42032c,40,56),(0x16e92bd8b16a8dfe4856c3,40,58),(0x28892157325a7962b41904,41,52),(0x85cd499f0bf30e850f793,41,56),(0x29c19c789d4b3d494668f0,42,47),(0x225881e0e2e6e2d11293d6,42,58),(0x2d993fccb489bd4051c1f6a,43,43),(0x189bad735d3194148a9335,48,48),(0x1dead8d564ee93effde98af,54,54)]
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
theorem conclusion : AffineWireTree.Solves t8572 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8572

namespace W113Vega13.C00.N8574
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8574
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8574.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x2902acbfff3f06b80a4c6e,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0xb6a662cda74e9d4c2f93c,0x101001010021,[.raw 2 0x377ddfd 10 0x1360201390224020306]⟩,⟨2,0xd6a924f5deb29f4df40ce,0x110101012001,[.raw 2 0x35dddfd 8 0x13802012f020c04]⟩,⟨2,0xa1dcd918656e3fb11dbc,0x1001010110002,[.raw 2 0x1f775ff 27 0x12d02053b1e380f352334052f052e01270e2102180c16040e5017]⟩,⟨2,0xfedce20957f5294574a8,0x110100211100,[.raw 2 0x35dfd5f 10 0x12e0204040133020604]⟩,⟨2,0x99276ce23d8c704c16706,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x890fdf99e5c0d5113607a,0x1001010210001,[.raw 2 0x1f77dfd 33 0x12d020a3b4b3901913546344b2f0527142318216620161914161a131a1002d41b]⟩,⟨2,0xa2f12ab515f2059e2554c,0x201001010011,[.raw 2 0x3f7ddf5 31 0x13602193264304b2e01280327012632240a1814170a16140f01c80c01af19]⟩,⟨2,0x9f6feeb7b6328616b92a4,0x110101010021,[.raw 2 0x35dddfd 14 0x13901380136022408012f020c04]⟩,⟨2,0x2740911813720ff2ee42e,0x110101000112,[.raw 2 0x35ddfd7 8 0x13102012d020304]⟩,⟨2,0xf765b42da6f2eefc007e8,0x110101001112,[.raw 2 0x35ddf57 27 0x53b1e380f352334052f052e01270e2102180c16040e5017012d02]⟩,⟨2,0x3acd0883c0058fe1708e4,0x1001210110100,[.raw 2 0x1f775df 29 0x53b1e390a36193405301e2d012628240220061d1618020d3c19013502]⟩,⟨2,0xa214bd152ee22b928b530,0x1001010102110,[.raw 2 0x1f777d7 8 0x12f020c04013802]⟩,⟨2,0xe91857ea1b0c36f5b13e,0x1001210100110,[.raw 2 0x1f777d7 26 0x4b390a364134323302274624101d06192e180610018c15013802]⟩,⟨2,0x2a7901db145f0690cab0e,0x1021010100110,[.raw 2 0x1f777d7 6 0x13902013802]⟩,⟨2,0x1238e02cebc0bc210ab770,0x210010000111,[.raw 2 0x3df7fd5 29 0x13002193b7d364b32192e03280227141814140a120a1101c80c01af17]⟩,⟨2,0x552598e5a0822471bd4dc,0x1210110101100,[.raw 2 0x1dd775f 31 0x193264304b2e01280327012632240a1814170a16140f01c80c01af19013602]⟩,⟨2,0x536ad64e9debac91d1b28,0x110101210001,[.raw 2 0x35dddfd 25 0x143823331431192d052514241620041d040d2d13012f020c04]⟩,⟨2,0x2bc0d1c64658e2b897dc4,0x10110101120,[.raw 2 0x3dd775f 14 0x1390138012f0224080136020c04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8574.length) := [(0x73c225e63182de74de9718,6,29),(0x1df9e900c29f83a52a470c,12,16),(0x60b11580d1755c7eb8feb0,12,26),(0x118796a8f373025e2d4c50,12,33),(0x1d86a29b227edd0d4542ec,13,14),(0xf0eb6a2d0637ddb3db338,13,24),(0xab5bc749a4d43930528c8,13,52),(0x31a1e2204bd7bb6d469fc,13,54),(0x16884ee3a62e4711776fc,14,39),(0x2dbb3fcff01ddcce669b9c,14,53),(0x90e483c704acae7d7a0b0,16,48),(0x57f894e5cd16c769f7ca8,17,54),(0x9b33dbb94f9581ff57e5c,18,54),(0x206a431bbf9c7d6c5ba660,18,59),(0x59589bc0babe042f4e420,19,54),(0x1f6eb1bac02342df8e53a,20,39),(0x20aa5f5a19d1faa4de7c5e,20,47),(0x1553693acf5a4d69f6ce0c,21,24),(0x5d4c0ddea25d6766e9940,21,47),(0x11703c185f977c2e04b7cc,21,48),(0x14de5db0df8e3130c40024,22,47),(0x68f72b264edd3162f165a,22,48),(0x7119ce27e7e8b133a9840,23,29),(0xebad964f2908bd4b4176c,23,55),(0x2e07c6beae339d68ffee0a,23,56),(0x92d14a24b7f4f14d87b04,24,25),(0x43e10f8b324ccfaeeb9a8,24,29),(0x44972e5ffd893b1659646,24,39),(0xd4693156c1667dd006d0,24,40),(0x1d1231562957a4b5ab7390,24,53),(0xaded11be975970583c4fe,24,55),(0x3ad775f8f0c5bd2907396,24,57),(0x29fdb960206639fd6b95dc,25,45),(0x32c9ee9f8e33ab5a66402,25,56),(0xd234999b48c7e975e6a4a,25,58),(0x1488662c792ebfa2783d16,26,46),(0x24191cc78630f7bbd4d74a,26,50),(0x641d917fe732362862268,29,29),(0x10af0a07865eb317db77e,29,39),(0x236b67b9193537abb1fe14,29,54),(0x12bc8298a2ade386a0434,30,36),(0x5726fa74ab9c0aca9491f2,31,48),(0x27eefedab2d456c21afe4c,31,59),(0x31f267af1af13bb2765888,32,36),(0x14578772c78a8eda7fdf66,32,46),(0x1fe27d087738a342250eaa,32,50),(0x1c8229838e9bc6f4c0ae78,32,52),(0x4e69a602c6f91138a92b52,32,58),(0x4121364dbf376346288864,32,59),(0x1f36d08ce13c1335ec036,33,50),(0x2f2f46e1b3142ce47c8a8a,33,53),(0x3478a5a5000e57f610ec4,36,38),(0x798bf3dcdc425519a9aac,36,42),(0x42e54b4157efb3cd10d2e,38,53),(0x9ec51bd7caa7edd6bd68,38,58),(0x60757f7541c1142ff535,39,48),(0x3ec4043c65048e5f09327,39,52),(0x344ee98d4694be17adde0,39,59),(0x14445ae6a500ce6a02a26,40,47),(0x7dd1552e49f300b926a60,40,48),(0x5a5bc90c3b8bc584055e5,40,56),(0x640ef90f011509c631a04,40,59),(0x3a4d47462a8a5ff66c29e,41,56),(0x13d8e78182655560200f1,42,47),(0x4a892ca2ac8c2d1404a16,42,59),(0x7c8efa776c6cc155da7aec,43,43),(0x213edec5553f9a12966af,43,46),(0x334323e6ef21d418dd734e,43,59),(0x30eb856709fc41012c6d83,45,45),(0x525fa51292a55970f47c5,46,59),(0x29ba34be3b815103430ab1,52,57),(0x27cc3fbdc6afecaad8ad7,52,59),(0x1cb1556b35eeb3f8f0e3e9,58,58)]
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
theorem conclusion : AffineWireTree.Solves t8574 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8574

namespace W113Vega13.C00.N8575
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8575
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8575.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0x12251ab2f465c5f798f03434,0x110101012001,[.raw 2 0x35dddfd 8 0x13802012f020c04]⟩,⟨2,0xfdda6255b16d55593edb4,0x110101011002,[.raw 2 0x35ddd7f 25 0x1380205390a340a330530052d021a02180216021502111915]⟩,⟨2,0x15ef3db77caa44fc1238ec,0x120101011001,[.raw 2 0x37ddd7d 6 0x13802013902]⟩,⟨2,0x176ae135a6529fd3b9282518,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0xb952d7cd1fdd3130fa5582,0x100100211100,[.raw 2 0x37dfd5f 12 0x12b02013901380133020608]⟩,⟨2,0xca54ec76d13be214fa29aac,0x201001010011,[.raw 2 0x3f7ddf5 31 0x13602193264304b2e01280327012632240a1814170a16140f01c80c01af19]⟩,⟨2,0x75d83e6297efed38d6b89c2,0x110100211100,[.raw 2 0x35dfd5f 10 0x12e0204040133020604]⟩,⟨2,0x1364b5a50a85653283a1398,0x110101211100,[.raw 2 0x35ddd5f 22 0x12a012901280127012614214620141a01af11013302]⟩,⟨2,0x3032418fb037286d549a94,0x100101211100,[.raw 2 0x37ddd5f 21 0x5340a320420021a0218020e0f0d01390138013306]⟩,⟨2,0x5f8959e747493331d45c644,0x110101011102,[.raw 2 0x35ddd5f 8 0x138020204013302]⟩,⟨2,0x5e1c5836be1b8be0f542c0,0x210110101100,[.raw 2 0x3dd775f 24 0x6430192f642e0428012632241e1e1e1801c8110136020c04]⟩,⟨2,0x724162d470cf7e979758f5c,0x110101001112,[.raw 2 0x35ddf57 19 0xa3505340221022002180216020e0f0f012d02]⟩,⟨2,0x749b225095efa6cc8f5f5c,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,0x3b12559d9784646ef977c9c,0x1001010111002,[.raw 2 0x1f7757f 8 0x12d020304013102]⟩,⟨2,0xe56c86573c640223fc4ce94,0x1001010100112,[.raw 2 0x1f777d7 25 0x5390a340a330530052d021a02180216021502111915013802]⟩,⟨2,0x790da4aed9af53fed98b6c6,0x1001010102110,[.raw 2 0x1f777d7 8 0x12f020c04013802]⟩,⟨2,0x58160ba91def691baa07ea4,0x1001010110002,[.raw 2 0x1f775ff 19 0x12d020a3505340221022002180216020e0f0f]⟩,⟨2,0x97843d996c0be01ed6373bc,0x210010000111,[.raw 2 0x3df7fd5 10 0x130020132020c020906]⟩,⟨2,0x42174615e03b6613d41d98,0x1210010000111,[.raw 2 0x1df7fd5 10 0x130020c040132020904]⟩,⟨2,0xc2a939d439d82ec16c24bb4,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x211063e5bf35c3cc6eb5c66,0x1010100112,[.raw 2 0x3f777d7 23 0xa3a05360534053002200418021602150f110138020c04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8575.length) := [(0xa0b079a84faf861f61c7730,3,45),(0x10085dd151691712455e89e58,3,48),(0x29082fcf4447598591f2a4c8,6,20),(0xb969ea50222da248b332e668,6,29),(0x1bf1da75b38304853109d108,6,48),(0x4716820e5252a3702bf89504,10,47),(0x35548d7567943801a3263800,12,15),(0x53173054a81c23ccd2651fdc,12,26),(0x1af184c5214f1c703f0599b0,12,29),(0x364eeba9a98ee4399a107524,12,32),(0x12f3cf5ad290723f8f8d4ce,12,38),(0xf26a61d90f81aefbb2cd3a,12,41),(0x12db5a8a30faffb3c0360e3a,12,45),(0x384113f665c655395c41623a,12,57),(0x1ef9be4a0a343689d413f2c8,13,14),(0x1b451dd66c21973022f6feb4,13,24),(0x6fea967485a83177e8073350,13,53),(0xcd907f0cfa6453ed6e8234,13,54),(0x51a7484bedc21f67a93a954,13,59),(0x4d35f06126f37f24318fefd0,14,36),(0x16ec06c5a83d15d2d526e430,16,24),(0x16614e2d260286421d2f39b0,20,24),(0x1e8d201e8fc60456063749c,21,47),(0x4044f26912e1440e546b6e0,22,47),(0x1fd1f86fb8cf0808f6533214,22,48),(0xfd0bb198bacb799f2cde834,24,25),(0x4d74cf0b8d9a2af846309fc,24,26),(0x1af9ef0f6cb2047cbed49d2,24,39),(0x72bbf2cd37b3e8f490ce656,24,47),(0x287ddda1eddae26a712c5856,24,51),(0x3445b502fda5f229cc261d40,24,53),(0x34ebb316ae7bb87ff8b44a34,24,54),(0x83b5d9f16260b2dd291a096,24,59),(0x4d8eb3eefcf0ea1dd81585e0,25,45),(0x353adbfa77bade256d1d710,25,48),(0x97190b6293714a0b2c48b8,26,56),(0xae77b22a9fc751feee948c8,29,54),(0x1734e8befa254e5980199f3e,31,56),(0xba96f60d1e5ea8e33945dc0,32,35),(0x6e739987f63120ee9c0b7af8,32,36),(0x2a62e528c4cb28849b536664,32,43),(0x810c9a0a3ec5699081953e48,32,45),(0x16955fedb434374f7edd9c08,32,46),(0x34bc42e2b2886180ec23a800,32,47),(0x33630c0f3a9c59bd34d5d30,32,52),(0x365ed6a49a6cef7853256bd8,33,36),(0x3cb415561470bb403e59e30,33,39),(0xb7d41cf47884c61c1b94c58,33,46),(0x10af4c3b5c4ba467bfd64c90,33,50),(0x1010c3724d7467feddeb14d0,33,53),(0x1014b4e1e31ed75ff0aa2618,33,59),(0x88a7f7ac75b430614af5da40,36,48),(0x6b50bf3c4c197f4d33cfd6,38,47),(0x435111ccfc4d37dc8f36000,39,57),(0x1ed7b73e35b239816a8a6954,45,48),(0x27fce927ecbd8d7f9f6b332,46,47),(0x49f051a10e474e20ace49fb,47,57),(0x2986f1fa41e1203a323c8876,48,48),(0xae336d0cf85eaf3a34bf5ec,50,56),(0xcea94598728469465c69a5b,52,57),(0x202e966e286f5b1afec3cdaa,53,57),(0x2fb2755753ecfb8d0f404818,54,54),(0x1e8045637504f35bddc92c6c,56,56),(0x6900cab88b622b1c20554e6,56,59),(0x808225a6eecd5a174e0a0a1e,57,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x794ba7a7d2d99e795d6da20,![1,-3,-1,-2,-1,0,1,4,1,0,3,-2,0]),(0x7d52a4f857cf7447f5370,![6,-29,-13,-19,-9,0,14,40,6,3,31,-16,0]),(0x606b08025d77e5283550a8,![24,1,-40,-4,24,-14,-20,7,-11,20,-16,-1,0]),(0xb7e7ef68b087228c60318,![11,-7,29,-12,13,-40,-16,28,12,-30,-14,27,0]),(0x330c7cf455e5eb1b9ebdb0,![6,-36,-19,40,28,-10,21,-25,32,-15,17,13,0])]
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
theorem conclusion : AffineWireTree.Solves t8575 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8575

namespace W113Vega13.C00.N8576
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8576
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8576.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x12de9df73e1c8d14,0x100100211100,[.raw 2 0x37dfd5f 10 0x12b020133020a020606]⟩,⟨2,0x216690bbba6d3280b,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x81b13b31d21c116f,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x2b71a8a26696aa70,0x1001010111002,[.raw 2 0x1f7757f 8 0x12d020304013102]⟩,⟨2,0xd32b73596a433600,0x110101011021,[.raw 2 0x35ddd7d 8 0x135020404013802]⟩,⟨2,0xe3b9933690cf98cc,0x201001010011,[.raw 2 0x3f7ddf5 33 0x13602193232304b2e322d0128012703263224141f0a180a16141001c80c01af1b]⟩,⟨2,0x226faf10629f3c02,0x110100211100,[.raw 2 0x35dfd5f 10 0x12b020a040133020604]⟩,⟨2,0x12c5a125307bedcac,0x1001010110002,[.raw 2 0x1f775ff 19 0x12d020a3505340221022002180216020e0f0f]⟩,⟨2,0x16b4b07ff02737e2a,0x110101001112,[.raw 2 0x35ddf57 19 0xa3505340221022002180216020e0f0f012d02]⟩,⟨2,0x6e9b7ac4227b0ffa,0x110101211100,[.raw 2 0x35ddd5f 22 0x12a012901280127012614214620141a01af11013302]⟩,⟨2,0x14e5649d683469738,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x125094241d97e8812,0x1001210110100,[.raw 2 0x1f775df 19 0x538052d0a240220021d0418020e0a0f013502]⟩,⟨2,0xf0ddf5cd2e87d8c,0x1210110101100,[.raw 2 0x1dd775f 33 0x193232304b2e322d0128012703263224141f0a180a16141001c80c01af1b013602]⟩,⟨2,0x28c2128d5bd282ba,0x210010000111,[.raw 2 0x3df7fd5 10 0x130020132020c020906]⟩,⟨2,0xc8e224a0aa580d52,0x1001010100120,[.raw 2 0x1f777df 8 0x138020135020404]⟩,⟨2,0x6f002754a27814b8,0x1001010101120,[.raw 2 0x1f7775f 12 0x12f020c0401360224020a06]⟩,⟨2,0x3e954803cdf77ffa,0x1211010000011,[.raw 2 0x1d77ff5 19 0x137020c0405340a320420021a0218020e0f0d]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8576.length) := [(0x1deecc90f2aba1ce0,3,32),(0x9720ceaac582bb430,6,14),(0xbf2e2a8a5fddb4728,6,29),(0x7b30cba8843260154,6,46),(0x1a256792e15cdb836,6,54),(0xa95bac59a850a6ab4,6,55),(0x5fead48289a93e560,10,23),(0xadffea0d7c1a65b8,10,40),(0x30be0daa8926ea136,10,50),(0x1400125d021a0fb96,10,53),(0x737ebfd27857b31e2,12,14),(0x63ad7260645e183de,12,15),(0x75ae47b807dbeb1f2,12,26),(0xf049242d85f4e6e0,12,31),(0x9ceeb4a8eceba305e,12,33),(0x514945117d3371c4,12,38),(0x20cab66a6448df9e,12,39),(0xe583637672f2b899,12,48),(0x38c8f41da02a781da,13,45),(0x1b52b9e66adfe5a3a,13,53),(0x1dd4ebebf984c6b18,13,54),(0x5eb7a3e54c8dac868,14,36),(0x2df3c546852303ae,14,52),(0x1d440113cabeacac2,14,53),(0x2f67941a367c48240,14,56),(0x131f59d818c65a8c8,16,24),(0x1736155a549c71be4,18,24),(0x31831bcbfc9a3fce,20,45),(0x1043e4936abcb94a4,21,24),(0x478195fc45a074838,21,36),(0xc556789240814ea,21,38),(0x1af5d3543de4f475e,21,47),(0x3b2de5e6d4748b78,21,50),(0x216ff27f64f34ad8e,21,56),(0x1f063be0515e1220,22,24),(0xf0ddf5cd2e87d8c,22,38),(0xe9d50650fb996544,22,47),(0x29b489fd7e080eaba,22,48),(0xcb216062db03fff8,22,56),(0x40f93dad52d5f5d0,23,54),(0x56b9d23a38f60874,24,32),(0x125f7004b6ca2003c,24,35),(0x35ceeb5e7e84dd7,24,39),(0x1006e7bd7f5cc41d,24,40),(0x389955502701de090,24,46),(0x4c011fff47fd29b60,24,50),(0x43519d74f8203b857,24,51),(0x60f379b4f2086c007,24,53),(0x4b19d0659caa2d4ba,25,45),(0x4018e75c43d3c92e4,25,46),(0x1024c4c7365b6d68,29,33),(0x235315e1491f1d67a,29,54),(0x8fdc234285664b8e4,32,36),(0x10a4506bfa2809de2,32,45),(0x505c829e224582ffc,32,46),(0x1acaa458598f89b46,32,47),(0x12d115f8eb45fc54e,32,50),(0x1e8ae34e5b23664a0,32,53),(0x74571ecc9bfacf74,33,36),(0x705ba96edc93dd2,33,38),(0x3d3f2b3efb31720,33,40),(0x47a88545860240fae,33,46),(0xe2332acf7335d0f8,33,50),(0x820a82373c5a16b16,33,53),(0x56f8580849afa101,45,47),(0x1467d4dbe7b4285ff,45,53),(0xcb6009e96d18e5183,46,48),(0x15f704e6568e626dd,46,56),(0x34ead17194d1ae26d,48,53),(0x62d4c4d709ddfea5,52,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x3ac320a64692584c4,![1,1,1,0,-2,-4,-1,3,0,1,2,1,0]),(0x679d253b2fdcf778,![1,-1,-3,4,3,2,-4,-4,-3,0,-1,3,0]),(0x28928b78d4930b0,![11,-2,27,2,-31,26,-12,-5,-9,-40,-13,1,0])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 4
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
theorem conclusion : AffineWireTree.Solves t8576 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8576

namespace W113Vega13.C00.N8578
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8578
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8578.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x155721eeb0,0x1010210101100,[.raw 2 0x1df775f 21 0x136020a3705350a3405330532061d0218020d0f11]⟩,⟨2,0xa16771f18c,0x110101001112,[.raw 2 0x35ddf57 19 0xa3505340221022002180216020e0f0f012d02]⟩,⟨2,0x957d81a550,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x78d10e8e50,0x1000120111100,[.raw 2 0x1fdf55f 8 0x137022404012c02]⟩,⟨2,0x2d4c6ea088,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x49ff252aa4,0x1001010201110,[.raw 2 0x1f77f57 25 0x12f020c0414350f3314312d2d052514241620041d040d2d13]⟩,⟨2,0x50f27f3194,0x110101211100,[.raw 2 0x35ddd5f 22 0x12a012901280127012614214620141a01af11013302]⟩,⟨2,0x63052b3ccc,0x101201010011,[.raw 2 0x377ddf5 21 0xa3705350a3405330532061d0218020d0f11013602]⟩,⟨2,0x8d95d43d60,0x1001010111200,[.raw 2 0x1f7757f 6 0x13702013102]⟩,⟨2,0x2b9154d89c,0x1011010200111,[.raw 2 0x1d77fd5 21 0x530052d052b021d0216041502140a0c0f11013202]⟩,⟨2,0x39a66791f4,0x1011011200011,[.raw 2 0x1d75ff5 10 0x133020a020606012b02]⟩,⟨2,0x66f712bd4,0x210010000111,[.raw 2 0x3df7fd5 10 0x130020132020c020906]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8578.length) := [(0x6a0da4c68ba,3,12),(0x1da69f94b70,3,24),(0x180ab94b010,3,36),(0x8fd3a85ab0c,3,48),(0x282cf55c860,6,6),(0x2b71d674950,6,29),(0x322e8aa7004,6,54),(0x45acb782cae,12,12),(0x16099c01944,12,13),(0x62c579104e,12,25),(0x470394e2b9c,12,26),(0x20533d1ec34,12,33),(0x53bed84a642,12,36),(0x18c83aecea3,12,48),(0x4996a569c5,12,50),(0x818ca594927,12,52),(0xd4ad254cf9d,12,55),(0x4354114184,13,53),(0x18163617660,13,55),(0x6f998c3960,14,14),(0x48d5cbfd8,14,38),(0x179894a24,14,39),(0x9e7aaac940,14,48),(0x14b83c4fa0c,14,53),(0xc99481ac50,14,54),(0x7d1e1e5ac8,16,55),(0x9dbfbbd498,17,29),(0x10205898c00,17,50),(0x117c55f040,20,52),(0x2d1531fde8,21,25),(0x51584d1030,21,47),(0x8d20edea60,22,36),(0x196da2212b8,22,47),(0x1744a242c0,23,29),(0x376dbcfdc8,24,24),(0x1066060ed0,24,29),(0x3b487d90dc,24,46),(0x24de683d84,24,47),(0x13aeb3d8c78,24,55),(0x70f5585958,25,29),(0x51584d1030,25,45),(0x47d4e08014,25,52),(0x3ff63ccf0,29,29),(0x3a8da3fc60,29,45),(0x74b939a340,29,47),(0xe9b88344cc,29,55),(0x78653edf0,32,32),(0x12157804d18,32,45),(0x9e7aaac940,32,46),(0xf497719c24,32,50),(0x16718a6509c,32,54),(0x6e7690d14,33,45),(0x1bcc087214c,33,46),(0xa654107f70,33,51),(0x3ad183a5494,33,53),(0x73f330e00c8,36,46),(0x3ead6daca7c,36,52),(0x3252c74e254,36,53),(0x43040c7d12,38,53),(0x2c0bed3028,38,54),(0x150b818524,39,52),(0x14d18cc47c,40,53),(0x247a203a87c,43,55),(0x39cf5509502,45,45),(0x6d6e8b3a7c,45,50),(0x520315b5936,45,53),(0x11627c0bb68,46,48),(0x3a99b80d61a,46,52),(0x4364913e394,46,55),(0x2f81624389c,47,52),(0x48bf17c610,48,55),(0x63f16b6642a,50,55),(0x427a9b23ac,51,52),(0x18c506e438e,51,55),(0x16d3d98b8d0,52,52),(0x113642c1bfe,52,54),(0xc10848fc28,53,54),(0x23e084591d6,54,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 64
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t8578 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8578

namespace W113Vega13.C00.N8580
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8580
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8580.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 7 → CachedRows.Data := ![⟨2,0x2616db07e,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x1c3d90d54,0x110101010021,[.raw 2 0x35dddfd 10 0x137020404012f020c04]⟩,⟨2,0x1c3d90d54,0x110101001112,[.raw 2 0x35ddf57 19 0xa3505340221022002180216020e0f0f012d02]⟩,⟨2,0x253b1dece,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x139b51636,0x110101211100,[.raw 2 0x35ddd5f 22 0x12a012901280127012614214620141a01af11013302]⟩,⟨2,0x23947d340,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013702]⟩,⟨2,0x79affd06,0x1011010200111,[.raw 2 0x1d77fd5 21 0x530052d052b021d0216041502140a0c0f11013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8580.length) := [(0x307f09ec78,2,12),(0x7c1856948,2,50),(0x11efd5cb08,3,13),(0x14095a475f,3,54),(0xe54bf554c,4,45),(0x109682b65c,6,10),(0x4123b1f44,6,22),(0x10517c5b6c,6,29),(0x3ff6b4aec,10,24),(0xfddd8e89c,10,50),(0x1ed6b48576,10,52),(0x2ebccebf59,10,54),(0x14cf7c798,12,14),(0xb14f71150,12,33),(0x25814f0a1e,12,45),(0x1ccc607014,12,47),(0x113e6b50f4,12,56),(0x148fb018c,13,13),(0x1528d4fc,13,14),(0x9109dc10,13,24),(0x30eab2e60,13,29),(0xa823552a,13,45),(0x47b5e4d34,13,56),(0xb798ace4,14,14),(0x2bf25c3a,14,39),(0x479e4265e,14,47),(0x1a8a6abd6,14,48),(0x25f3759e,14,50),(0x1f9c84f92,14,53),(0x72c3d40a9,14,54),(0x20be64b66,14,56),(0x64f7995a,21,47),(0x2d5ee08b8,22,47),(0x3b1c43b78,22,48),(0x24b29dd9c,22,50),(0xf82ee967,22,54),(0x528a3f9e,24,39),(0x16a7120c,24,40),(0x1a8a6abd6,24,46),(0x592d1c35a,24,50),(0x272654f7c,24,51),(0x2a85d05c0,24,53),(0x13037f88f,24,54),(0x289240046,24,55),(0x4742e504a,24,56),(0x163e47820,25,29),(0xc9ee7478,25,56),(0x5c0a54f54,26,47),(0x35ebcf4b0,26,56),(0x1ed8a25ac,32,35),(0xfafe9ab6,32,43),(0x437a589e,32,45),(0xada81120,32,46),(0x306485fcc,32,47),(0x8448fa632,32,50),(0x37ac7cea,32,51),(0x32f620d9a,32,53),(0x13037f88f,32,54),(0x838bc01d4,32,55),(0x6924a428,33,35),(0x2606ff11e,33,36),(0x23aa0b1e9,33,43),(0xb107f53f3,33,46),(0x62be6042,33,50),(0x2eec5530a,33,53),(0x789eced8f,33,55),(0x29c5bd12,33,56),(0x3b01df458,35,45),(0x5220bacf8,47,48),(0xfc6923cb,47,54),(0xac8a38f72,47,56),(0x61e74d0c3,48,56),(0x86a006582,56,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0xf9dedd94,![0,2,1,0,0,2,1,-3,-1,-3,-4,1,3]),(0x164c44c5c,![1,-1,-3,0,2,4,-2,-1,-1,-1,1,-2,-2])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 59
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t8580 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8580

namespace W113Vega13.C00.N8582
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8582
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8582.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x74626fc009b8,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x28bf11de3845,0x110101010021,[.raw 2 0x35dddfd 10 0x139022404012f020c04]⟩,⟨2,0x3c6e403c67df,0x110101011021,[.raw 2 0x35ddd7d 10 0x1350204040138020c04]⟩,⟨2,0x34ccf07575e6,0x1020110101100,[.raw 2 0x1fd775f 6 0x13602013902]⟩,⟨2,0x25beaba571fe,0x121001010011,[.raw 2 0x377ddf5 6 0x13902013602]⟩,⟨2,0x1d0b59896530,0x1001010100120,[.raw 2 0x1f777df 10 0x138020c040135020404]⟩,⟨2,0x1ad95008c467,0x110101000112,[.raw 2 0x35ddfd7 8 0x13102012d020304]⟩,⟨2,0x3a1eff9e6c83,0x110101001112,[.raw 2 0x35ddf57 19 0xa3505340221022002180216020e0f0f012d02]⟩,⟨2,0x5952ef5f5348,0x110101211100,[.raw 2 0x35ddd5f 22 0x12a012901280127012614214620141a01af11013302]⟩,⟨2,0x1bb7f58383da,0x1001210110100,[.raw 2 0x1f775df 23 0x53805360534052d0220021d0418020d0a0c0a13013502]⟩,⟨2,0x937b424cd37a,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013702]⟩,⟨2,0x2e2d09d25f14,0x1001010110002,[.raw 2 0x1f775ff 19 0x12d020a3505340221022002180216020e0f0f]⟩,⟨2,0x8a0280388846,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x41e935bd6f18,0x210010000111,[.raw 2 0x3df7fd5 10 0x130020132020c020906]⟩,⟨2,0x31b7d743006,0x1210010000111,[.raw 2 0x1df7fd5 10 0x130020c040132020904]⟩,⟨2,0xf9023859bd0,0x1011010200011,[.raw 2 0x1d77ff5 21 0x139013601330605340a320420021a0218020e0f0d]⟩,⟨2,0x113476191a16,0x110101201110,[.raw 2 0x35ddf57 30 0x143723352334142f032702213a200819161608130810640101a519012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8582.length) := [(0x4bcee13b536c4,3,13),(0x1048e2dfcdfe4,3,15),(0xfaf2994cd664,3,26),(0x192c9f29a6b5e,3,48),(0x22e5f08a50f4,6,21),(0x4a219526ee418,6,29),(0x807590fd9b8,6,38),(0xcb5be3953c0,6,39),(0x330e8b8a92250,6,55),(0x2c27c8f1b6838,12,17),(0xb419c75c5540,12,18),(0x2f6075b51148,12,23),(0x581e2c54860,12,24),(0x52f2c39e36298,12,26),(0x20d7eab97a110,12,32),(0x125fdb742fb54,12,33),(0x4ff851d86409c,12,52),(0x9a307e8c52b4,13,14),(0x458ece5dffc8,13,53),(0xc702eef4616e,13,57),(0x7c2d08eaa8b0,14,14),(0x5b4ad516cbc,14,31),(0x1d3cc194c3a,14,38),(0xc2f615d1ae88,14,47),(0x3f75b6519378,14,48),(0xe5abc9eb83da,14,53),(0x28c6e68a9f6a4,14,54),(0x128d1bc4e6e4,15,45),(0x71bd1e88b344,17,56),(0xc2bc13611ec,18,24),(0x149aace93e86,21,50),(0x9a7146139d02,21,54),(0x86d1f8c0f78c,21,56),(0xd4809cdc842a,22,47),(0x9e22f1c34a6c,22,48),(0x21527fd4a0f92,22,50),(0x144c97a825f80,22,54),(0xd6ff24d544cc,22,56),(0x6d96053c376,23,54),(0x14fe21a9f62d8,23,57),(0x8b698e416a08,24,35),(0x119a6374a106,24,39),(0x14c2d7df7fe4,24,40),(0x371f0962fd36,24,50),(0x1241169b1d52e,24,53),(0x3fb143274f14,24,57),(0xd8ebcba48130,25,45),(0x8094b62b9762,25,46),(0xa8fcf4c177ae,26,45),(0x137c8ca7d46d4,29,57),(0x418d5a67ddfa,31,54),(0xf3c03421dfc,32,35),(0xd4a519666960,32,46),(0x2de4b986b544e,32,50),(0x5dff864331fc,32,51),(0xd8e595370664,32,52),(0xa09885955ba0,32,54),(0x11d2a8bf11070,32,55),(0x5ebf08a107fe,32,56),(0x25cfd830df3ec,33,46),(0x5784ebbadfac,33,48),(0x886c55bce914,33,50),(0x3113e8d0c8e94,33,53),(0x13aca66633b9,40,54),(0xd70fc439c613,45,45),(0x21cf2b5c1fd1,45,50),(0x27b6017ac6440,45,53),(0x115d45ac01544,46,48),(0xfd07d57f4a4c,50,57),(0xa554134123c,52,54),(0x286470058cb34,52,56),(0x1a5e1c52b73a4,53,54),(0x18732c54379db,54,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 73
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t8582 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8582

namespace W113Vega13.C00.N8583
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8583
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8583.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0xc0532628b6,0x1001010101120,[.raw 2 0x1f7775f 10 0x12f020c040137020404]⟩,⟨2,0x218ff36d282,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x35121ef1bc,0x1001010100120,[.raw 2 0x1f777df 10 0x138020c040135020404]⟩,⟨2,0x3c3c35e6ac,0x110101010021,[.raw 2 0x35dddfd 10 0x137020404012f020c04]⟩,⟨2,0x748e9567dc,0x110101011021,[.raw 2 0x35ddd7d 10 0x1350204040138020c04]⟩,⟨2,0xb44c54c8d2,0x1000120101100,[.raw 2 0x1fdf75f 17 0x139020530052f0220021d0217040d0a0d]⟩,⟨2,0x976eadb7da,0x110201010011,[.raw 2 0x35fddf5 10 0x1370204040139020904]⟩,⟨2,0x58a42e9ae4,0x111021000011,[.raw 2 0x357dff5 8 0x12c020139020404]⟩,⟨2,0x80865f9414,0x1000120111100,[.raw 2 0x1fdf55f 8 0x139020404012c02]⟩,⟨2,0xb5beff158,0x1011010200011,[.raw 2 0x1d77ff5 19 0x133020a0405340a320420021a0218020e0f0d]⟩,⟨2,0x6e9c9b0de2,0x1001010110002,[.raw 2 0x1f775ff 19 0x12d020a3505340221022002180216020e0f0f]⟩,⟨2,0x4501f9c068,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0xaf6eb59f3c,0x110201000011,[.raw 2 0x35fdff5 22 0x13702012a01290128012701261421141a461801af11]⟩,⟨2,0x83c60edb8,0x211010000111,[.raw 2 0x3d77fd5 10 0x1300209040132020c04]⟩,⟨2,0x464c65cf92,0x1211010000111,[.raw 2 0x1d77fd5 10 0x130020c020906013202]⟩,⟨2,0x12399a27ec6,0x1001010200011,[.raw 2 0x1f77ff5 22 0x13302012a012901280127012614214620141a01af11]⟩,⟨2,0x3b295fa14,0x1010200011,[.raw 2 0x3f77ff5 35 0x137012f012d060f36062112200219021602150213021206110210020f060d3c0c371b]⟩,⟨2,0x2fb8a258cc,0x110101200110,[.raw 2 0x35ddfd7 31 0x69385037323101273e200a1d0a190a150a13141001a00c01b417012d020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8583.length) := [(0x6fb9863f19c,3,13),(0x5eafa3a9388,3,26),(0xb63f21fe6c,3,38),(0x12cf716a6a,3,40),(0x3e7c9cd5ad2,3,47),(0x1488ff43930,6,14),(0x46e563fea58,6,29),(0x71975f6d70,10,21),(0x1d43e98ae4,10,29),(0xbd29d5bc4,10,38),(0x768add6336,10,40),(0x7406e9c7ec,12,14),(0x525bc94930,12,15),(0xa4e161d650,12,17),(0x3c438a863a8,12,26),(0x4cba656c57c,12,33),(0x3231224f0bc,12,52),(0xe6cb887cc0,13,14),(0x117c88f77b8,13,33),(0x67753c36ce,13,45),(0x182f7268df8,14,14),(0x2854b2b3a,14,38),(0x972422882,14,39),(0x3d3b4b5e786,14,53),(0x121d1a280d4,14,54),(0x11083d1f3a,14,55),(0x19977a630da,14,57),(0x8b7e68d300,17,24),(0x586e43ee20,17,25),(0x24571225714,17,35),(0x2942cc4690,17,56),(0x841a560b3c,18,32),(0x2942cc4690,19,45),(0x5aaa31f27c,21,32),(0xb473d13b66,21,56),(0x41b6640b70,22,25),(0x1315a85f0fc,22,47),(0x1ab7ab4001a,22,56),(0x4e4584ff718,22,57),(0x41b6640b70,23,24),(0x58401db170,24,29),(0x3d4eadae72,24,38),(0x30fd9c344,24,39),(0xa456a8c20,24,40),(0x1cd4e4f8bda,24,50),(0x6e1a37877ca,24,55),(0x3d1ed07d13c,24,57),(0xb3e5c52eb8,25,45),(0x22f6d3ff950,26,45),(0xb3e5c52eb8,26,46),(0x1858b040a44,32,32),(0x25a6650d8,32,40),(0x11b752c94ee,32,46),(0x6e5ee440f4,32,52),(0x41f94444aa,32,55),(0x2093b02b264,32,56),(0x52843b0f94e,32,57),(0x26fd309aff2,33,45),(0xdefd60a9dc,33,46),(0x55e25cb998,33,50),(0xa4692fe53c,33,51),(0x60d37382de6,33,53),(0xa817dcc8ea,33,55),(0x16f4deb3f94,33,57),(0x25483ed55f6,45,45),(0x1631e1fb3,46,56),(0x3216ecc9713,52,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 65
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t8583 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8583

namespace W113Vega13.C00.N8587
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8587
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8587.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 7 → CachedRows.Data := ![⟨2,0x48654,0x1001010200110,[.raw 2 0x1f77fd7 12 0x13702013401320131020008]⟩,⟨2,0x3aef6,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x2b54b,0x1001010111002,[.raw 2 0x1f7757f 10 0x1350132012d06013102]⟩,⟨2,89275,0x210010000111,[.raw 2 0x3df7fd5 25 0x130020536053505330f32052e052c041d021804111e0c1415]⟩,⟨2,98752,0x110020000111,[.raw 2 0x35fffd5 24 0x1300203c23604290b2702de242821461d6e186e1705d511]⟩,⟨2,57079,0x110101000112,[.raw 2 0x35ddfd7 10 0x1310201350132012d06]⟩,⟨2,39482,0x1011011200011,[.raw 2 0x1d75ff5 12 0x13401330131020608012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8587.length) := [(6029,0,0),(13657,0,1),(12137,0,2),(12715,0,3),(12895,0,4),(12082,0,5),(11141,0,6),(11819,0,7),(11715,0,8),(12242,0,9),(11168,0,10),(13555,0,11),(12662,0,12),(5464,1,1),(12037,1,2),(12149,1,3),(11911,1,4),(12626,1,5),(13066,1,6),(12565,1,7),(12569,1,8),(12312,1,9),(13165,1,10),(11840,1,11),(12198,1,12),(6223,2,2),(12213,2,3),(12264,2,4),(12404,2,5),(12912,2,6),(12588,2,7),(12709,2,8),(12481,2,9),(12864,2,10),(11874,2,11),(12185,2,12),(0x4223e0,2,36),(6220,3,3),(12296,3,4),(12455,3,5),(12164,3,6),(12289,3,7),(12252,3,8),(12332,3,9),(12216,3,10),(12536,3,11),(12477,3,12),(6062,4,4),(12443,4,5),(12606,4,6),(12376,4,7),(12371,4,8),(12244,4,9),(12644,4,10),(12246,4,11),(12297,4,12),(6179,5,5),(12111,5,6),(12308,5,7),(12308,5,8),(12382,5,9),(12105,5,10),(12515,5,11),(12450,5,12),(6360,6,6),(12548,6,7),(12664,6,8),(12521,6,9),(12569,6,10),(11788,6,11),(12135,6,12),(0xdd24c,6,36),(6267,7,7),(12539,7,8),(12463,7,9),(12512,7,10),(12078,7,11),(12307,7,12),(8019,7,53),(6299,8,8),(12447,8,9),(12584,8,10),(11926,8,11),(12227,8,12),(6196,9,9),(12491,9,10),(12155,9,11),(12340,9,12),(6213,10,10),(11949,10,11),(12184,10,12),(6492,11,11),(12564,11,12),(6248,12,12),(80523,12,13),(0xc7be0,12,17),(0x475ff,12,25),(54389,12,27),(0x2a1d4,12,28),(21857,12,31),(0xc53c0,12,33),(39489,12,38),(4160,12,42),(0x4731e,12,43),(0x1ac79,12,45),(0x3d251,13,36),(0x77e0a,13,53),(0x1e771,14,29),(0x3d8e0,14,36),(0x443a7,14,44),(0x238f4,14,48),(0x496ff,16,53),(0x3ca17,18,52),(35551,20,24),(0x223cb,21,50),(0x29643,21,52),(0x32e09,22,52),(97120,23,52),(31392,24,29),(0x3c635,24,36),(4240,24,39),(0x58c0a,24,46),(0x142c4d,24,49),(0xadecf,24,50),(0xd7c93,24,51),(0xc8eef,24,52),(0x48023,24,53),(83183,24,54),(0x21ad4,25,36),(28552,25,52),(16787,25,53),(0x6f7c5,27,36),(0x202fa,29,29),(4182,29,40),(39340,29,45),(81515,29,51),(0x25fd8,29,54),(38350,31,36),(0x293b8,32,46),(0x3710a,32,50),(0x3b894,32,52),(0x18815,33,36),(4527,33,39),(0x505f1,33,46),(0x426c0,33,51),(17118,33,52),(0x49b93,33,54),(0x1cadd,33,55),(0x576c1,36,48),(0x12d16d,36,53),(0xea78d,36,54),(82576,36,55),(18112,39,49),(211,40,40),(0x21ca5,43,46),(67005,44,48),(0x4d4b7,45,46),(0x242edb,45,50),(0x847f2,45,51),(0xbba0f,45,52),(0x25182,45,53),(0xf3c83,46,48),(0x10d292,46,50),(0x236b5,46,54),(0xd549b,47,54),(0xa3dc0,48,53),(0x3b9db,50,53),(0xf75e3,50,54),(0x96f39,51,53),(0x16d0a0,53,54),(59704,53,55),(0x12dbdc,55,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1484,![37,-40,-8,-4,-15,9,17,5,4,-3,20,-12,-3]),(8916,![1,1,1,2,4,2,0,-4,-1,0,1,-4,0]),(276,![40,-5,-23,13,1,5,-36,-16,-23,-7,-30,39,14])]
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
theorem conclusion : AffineWireTree.Solves t8587 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8587

namespace W113Vega13.C00.N8588
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8588
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8588.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x3f250795476c27e,0x110101012001,[.raw 2 0x35dddfd 8 0x13702012f020c04]⟩,⟨2,0x545ee1852a13073e,0x1001010102110,[.raw 2 0x1f777d7 8 0x12f020c04013702]⟩,⟨2,0x5dd40cd783bf82c8,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x1c9ffb729da4dde8,0x110101011002,[.raw 2 0x35ddd7f 8 0x137020133020204]⟩,⟨2,0x349119595b97d84,0x1011010200111,[.raw 2 0x1d77fd5 21 0x530052d052b021d0216041502140a0c0f11013202]⟩,⟨2,0x2d29b82f60589226,0x1001010111002,[.raw 2 0x1f7757f 10 0x1350132012d06013102]⟩,⟨2,0x3dfa4f3043ab978,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,0x13a848d497578354,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x1ced41eb1939a236,0x110101001112,[.raw 2 0x35ddf57 10 0x1350132013106012d02]⟩,⟨2,0xf6fb44b28f2b5e2,0x1001011210011,[.raw 2 0x1f75df5 22 0x12a01290128012701261421141a461901af11012e02]⟩,⟨2,0x124f92079f8cc2b2,0x110101011102,[.raw 2 0x35ddd5f 8 0x137020204013302]⟩,⟨2,0x35a13ecdfedd16a,0x110101211100,[.raw 2 0x35ddd5f 22 0x12a012901280127012614214620141a01af11013302]⟩,⟨2,0x14123f667ab70f26,0x110020000111,[.raw 2 0x35fffd5 24 0x1300203c23604290b2702de242821461d6e186e1705d511]⟩,⟨2,0x243a49120068493e,0x210010000111,[.raw 2 0x3df7fd5 25 0x130020536053505330f32052e052c041d021804111e0c1415]⟩,⟨2,0x7eae02808758d2,0x110100211100,[.raw 2 0x35dfd5f 27 0x5340530052e052d0a2b02210420021d02140a0c14150133020604]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8588.length) := [(0x1a5f3893c740898d0,1,12),(0x1281f2359172108f0,1,24),(0x96387bf18f89b932,1,47),(0x11d0f2e60138bd502,4,47),(0x7930aff31d0360b4,4,51),(0x167544176a0fd8634,12,13),(0xcc12c2c5c8bc16d4,12,26),(0x1bee73c9de14472b8,12,29),(0x91e7d2dbac831538,12,33),(0x61b422d68d9f2add2,12,43),(0x285d1a5fb683200e2,12,50),(0x5b6c1d3601bf6d976,12,53),(0x4f3e39e72bd3b4c,13,53),(0x4d6bb4f72ee4c8e0,14,29),(0x9099b2f61ee3d90,14,36),(0x7d603b0e52c03a4,14,39),(0x623e8f6abc843116,18,52),(0x25b4e7cede96efc,21,21),(0xd08cf448f8e4a668,21,36),(0x227e4b24b52664c8,21,45),(0x87ea2eebe802e9c6,21,54),(0x5f456254ecdcbca,23,52),(0x310c28dbf7ed278,24,29),(0x63e822bc6a2a270,24,36),(0xa2be16beb78e212,24,39),(0x3c632dcf57fdd006,24,46),(0x3d633192bcd21330,24,47),(0xbcbc7cbcae285828,24,49),(0x590aec943ea3a21e,24,50),(0xd0e36cad18c157d2,24,51),(0xcf233ea3277bec6e,24,52),(0xcf5ba817f1a0959c,24,55),(0x3f87edb6b61ef024,25,29),(0x199f2b31d8561d44,25,46),(0x40df85814eccbf58,27,36),(0x275c2888f82a2ba0,29,29),(0x478e15f4b24c0e4,29,39),(0x9415d9ebab13da6a,29,47),(0x15a27e7a74f7b51e,29,49),(0x19313dcd9f824a0c,31,48),(0x1504df4ad6d3a9518,32,46),(0x70d50ffc8b5c9a62,32,51),(0x910e11e1c5329c10,33,36),(0x3693318817d28d00,33,47),(0x6410db3b9e9ed0a2,33,50),(0x983146ff30eeee78,35,45),(0x292b8855d0a39c44,36,38),(0x1532a671b5611bb72,36,49),(0x1d16f3a4ce803217a,36,53),(0x246dc780de5176be2,36,55),(0xc6cc2132fa1550e,38,49),(0xec32229e671341,38,55),(0x563e54f577d149c,39,48),(0x17fbf964eb4deb91,39,53),(0x2cb55d8edcc78e2c,43,43),(0xd06ce04e41f3c584,43,47),(0xa45da01ad7989853,43,50),(0x6e847e3e98c47582,44,48),(0x7ec17128f398d34d,45,45),(0xd3151eace0c6aeff,45,46),(0xa16076388ce42d8d,45,51),(0x3af77c3975d6062f,45,54),(0xad8a582178567b09,45,55),(0x1d0125a7f5ced7b4,46,54),(0x47ed625f763a5a3f,47,47),(0x6ff9aa97b4e6cf43,47,48),(0x148abaecdd9fc3ba4,47,52),(0x8fdd7986e74a49c1,48,48),(0xba1f364a957f5626,48,51),(0x21c41a17719754667,48,53),(0x168352fbfd7553d62,48,55),(0x462414ae65aa91d1,51,52),(0x3ee01a222385ff83,52,53),(0x993bbcfadf4e1de1,52,54),(0x1751f2f96b1778325,52,55),(0x1444149e9b20d162,54,55),(0x290a1874a83cbd480,55,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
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
theorem conclusion : AffineWireTree.Solves t8588 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8588

namespace W113Vega13.C00.N8590
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8590
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8590.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,71144,0x100100211100,[.raw 2 0x37dfd5f 12 0x12b02013401330131020608]⟩,⟨2,0x3672c,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x2970b,0x1001010111200,[.raw 2 0x1f7757f 10 0x1370135013206013102]⟩,⟨2,36371,0x1001010111002,[.raw 2 0x1f7757f 10 0x1350132012d06013102]⟩,⟨2,0x30d6d,0x1001010201110,[.raw 2 0x1f77f57 14 0x12f020c04013401320231012d08]⟩,⟨2,0x22867,0x110101001112,[.raw 2 0x35ddf57 10 0x1350132013106012d02]⟩,⟨2,5079,0x1011010200111,[.raw 2 0x1d77fd5 28 0x29337029336042a0b29281d281a028416019615280f088113013202]⟩,⟨2,9400,0x1211010000111,[.raw 2 0x1d77fd5 23 0x536053505330530052e02180211020e040d0f13013202]⟩,⟨2,0x1f87d,0x210010000111,[.raw 2 0x3df7fd5 10 0x130020132020c020906]⟩,⟨2,8997,0x1210010000111,[.raw 2 0x1df7fd5 10 0x130020c040132020904]⟩,⟨2,5642,0x1011011200011,[.raw 2 0x1d75ff5 12 0x13401330131020608012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8590.length) := [(4135,0,0),(7476,0,1),(7901,0,2),(8061,0,3),(8004,0,4),(8157,0,5),(7710,0,6),(7965,0,7),(7927,0,8),(7875,0,9),(7751,0,10),(7811,0,11),(7950,0,12),(0x33950d,0,36),(4483,1,1),(8545,1,2),(8113,1,3),(7644,1,4),(7853,1,5),(8582,1,6),(8195,1,7),(8206,1,8),(7522,1,9),(7805,1,10),(7473,1,11),(7904,1,12),(4420,2,2),(8548,2,3),(7588,2,4),(8258,2,5),(8317,2,6),(8452,2,7),(8180,2,8),(6906,2,9),(7279,2,10),(6968,2,11),(7880,2,12),(4276,3,3),(7502,3,4),(8038,3,5),(8261,3,6),(8618,3,7),(8052,3,8),(7032,3,9),(7425,3,10),(7420,3,11),(0x71717a,3,12),(0x1e4482,3,36),(0x382503,3,46),(0x1445d1,3,52),(4428,4,4),(8504,4,5),(7148,4,6),(6966,4,7),(7815,4,8),(8603,4,9),(8022,4,10),(7743,4,11),(7982,4,12),(4427,5,5),(7217,5,6),(7332,5,7),(7847,5,8),(7753,5,9),(7611,5,10),(7040,5,11),(7976,5,12),(4570,6,6),(8929,6,7),(8205,6,8),(7357,6,9),(7899,6,10),(8091,6,11),(7896,6,12),(0x4744dd,6,36),(1142,6,40),(0xc99ca,6,46),(4664,7,7),(8134,7,8),(6968,7,9),(7545,7,10),(7964,7,11),(7908,7,12),(3998,8,8),(7649,8,9),(7844,8,10),(7787,8,11),(7906,8,12),(4657,9,9),(8806,9,10),(8945,9,11),(7998,9,12),(4303,10,10),(8818,10,11),(7991,10,12),(0xb2567,10,24),(4768,11,11),(7988,11,12),(0x5bd17b,12,12),(0x4ac26,12,17),(0x74ab7,12,24),(113,12,25),(0x4c8cc,12,26),(0xb82ad,12,29),(0xd5a87,12,33),(0x22b5ae,12,47),(0x263c9,12,53),(0x7f778,12,55),(0xa2fd4,14,36),(59708,18,52),(3712,23,29),(36118,23,36),(2249,23,39),(0x5cdc4,23,52),(32149,24,29),(10085,24,39),(0x1a699,24,49),(0x2763c,24,50),(0x306b9,24,51),(0x1fbe0,24,54),(0x49060,25,52),(888,29,39),(10619,29,40),(0x2c529,29,51),(0x2545d,29,52),(0x6a685,31,36),(7940,31,46),(0x59f02,32,46),(0x4cc11,32,50),(0x2a53b,32,51),(0x40231,32,52),(2712,33,39),(0x1ed66,33,46),(194,33,50),(86301,33,51),(0x19754,33,52),(0x4a518,36,45),(0x39257d,36,46),(0x32647,36,47),(0x7e761,36,51),(0x14ddef,36,53),(12436,38,46),(3536,38,53),(67070,39,49),(35877,39,53),(13803,39,54),(60929,39,55),(0x126be5,43,50),(0x98a60,45,50),(58048,45,52),(0x6bb44,46,48),(0x8c0a4,46,55),(0x71d78,47,47),(0x3056b,47,51),(0x20d154,48,53),(0x126954,50,53),(0x61b16,50,54),(0xc34a6,50,55),(0x21cfc,51,54),(0x15e7ac,51,55),(0xc3a80,52,53),(0x1427fd,52,55),(0xf8edf,54,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(250,![15,-36,-14,12,-26,-32,8,40,-5,-7,0,40,-1]),(26096,![4,-4,-1,-1,-3,4,3,-1,2,1,2,-4,0]),(837,![1,17,31,24,-18,3,20,28,8,-40,-24,-29,-2]),(6303,![4,-4,-2,1,-2,0,1,1,0,0,1,1,0]),(787,![40,-36,-18,7,-20,2,8,5,-3,-3,10,15,0]),(841,![17,-21,8,5,21,33,-40,-21,-8,-8,-16,-27,0])]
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
theorem conclusion : AffineWireTree.Solves t8590 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8590

namespace W113Vega13.C00.N8591
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8591
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8591.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x30b3c,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,83239,0x100100211100,[.raw 2 0x37dfd5f 19 0x12b02143705360f3405330a2508190c152d0f]⟩,⟨2,0x2a640,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x2553a,0x1001010111002,[.raw 2 0x1f7757f 10 0x1350132012d06013102]⟩,⟨2,19274,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,49870,0x210010000111,[.raw 2 0x3df7fd5 23 0x130020537053405330a32052c021d02180611140c1413]⟩,⟨2,64982,0x1001010201110,[.raw 2 0x1f77f57 27 0x12f020c0419370f360a312d2d0a250a241420021d0619020d2d15]⟩,⟨2,21198,0x110101211100,[.raw 2 0x35ddd5f 22 0x12a012901280127012614214620141a01af11013302]⟩,⟨2,0x35510,0x110101001112,[.raw 2 0x35ddf57 10 0x1350132013106012d02]⟩,⟨2,14812,0x1001010110102,[.raw 2 0x1f775df 8 0x12d020204013702]⟩,⟨2,2235,0x110101210001,[.raw 2 0x35dddfd 27 0x19370f360a312d2d0a250a241420021d0619020d2d15012f020c04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8591.length) := [(14505,0,0),(31209,0,1),(31378,0,2),(29822,0,3),(30234,0,4),(30597,0,5),(30673,0,6),(30807,0,7),(29930,0,8),(30793,0,9),(31057,0,10),(30260,0,11),(30438,0,12),(14956,1,1),(29867,1,2),(31023,1,3),(30265,1,4),(30186,1,5),(30180,1,6),(30416,1,7),(30636,1,8),(30117,1,9),(30128,1,10),(30633,1,11),(30403,1,12),(14754,2,2),(30832,2,3),(30630,2,4),(29753,2,5),(30337,2,6),(30301,2,7),(30800,2,8),(30439,2,9),(29656,2,10),(31074,2,11),(30687,2,12),(14322,3,3),(30939,3,4),(30889,3,5),(31513,3,6),(29877,3,7),(31016,3,8),(30961,3,9),(30574,3,10),(29598,3,11),(30177,3,12),(15007,4,4),(30453,4,5),(30073,4,6),(30893,4,7),(30074,4,8),(30240,4,9),(30641,4,10),(30505,4,11),(30481,4,12),(14550,5,5),(30274,5,6),(30904,5,7),(30422,5,8),(30925,5,9),(29707,5,10),(31749,5,11),(31020,5,12),(14829,6,6),(30742,6,7),(29919,6,8),(30014,6,9),(30496,6,10),(30789,6,11),(0x2088f5,6,12),(0x9bc52,6,29),(54279,6,39),(86262,6,47),(0x1cb60d,6,52),(0x304cad,6,54),(14843,7,7),(30826,7,8),(30307,7,9),(30223,7,10),(29905,7,11),(30196,7,12),(14902,8,8),(30310,8,9),(30798,8,10),(30625,8,11),(30499,8,12),(14928,9,9),(30665,9,10),(30050,9,11),(30136,9,12),(14831,10,10),(31145,10,11),(30778,10,12),(0x24e6fa,10,36),(14462,11,11),(29754,11,12),(0x135284,12,12),(0x22ca1b,12,24),(0x39a44,12,32),(0xfb39c,12,45),(0x2a2f89,12,48),(0x2573d0,12,50),(0x1ca441,12,53),(0x1a999,13,29),(0x6fb7f,13,36),(0x54902,13,53),(0x2f451,14,29),(0x3ad2e,14,36),(8495,14,39),(0x47fdd,14,53),(0x3629b,17,36),(68813,21,24),(92505,21,47),(94928,23,52),(0x28216,24,32),(9657,24,39),(0x2cfce,24,46),(0xa36b5,24,47),(0xd1105,24,54),(0xf01ba,24,55),(49693,25,25),(19317,25,29),(57229,25,47),(73005,28,36),(1129,29,29),(0x2a044,29,36),(1459,29,39),(0x1b9c4,29,52),(29334,31,52),(96665,32,36),(79995,32,46),(0x45563,32,47),(0xb783f,32,50),(0x1d729,32,52),(0x6d5f3,32,54),(0x1ff75,32,55),(0x80a0b,33,46),(73248,33,51),(0x596c4,33,52),(0x8ea63,33,55),(0x1067fa,35,36),(11575,36,39),(0x2325c,36,46),(0x853da,36,52),(0x1b41b7,36,53),(0x30821,36,55),(14030,38,53),(10333,38,55),(39515,39,53),(0x527bd,45,47),(0x52774,45,50),(0x201124,45,52),(0x7a13e,47,48),(0x80dd9,47,52),(0x4d522,48,53),(0x110671,48,54),(0x8e785,48,55),(0x62dd0,50,52),(0x1f077,50,53),(0x3d5c2,50,54),(0x564b9,52,52),(30201,52,55),(0x3f235,53,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1425,![2,-28,-4,-8,-24,-14,19,40,23,3,16,-10,-14]),(508,![24,-18,-28,37,-5,-35,-18,12,-3,0,-23,40,16]),(4167,![4,-2,-1,2,0,3,-1,-2,1,-3,0,-3,-2]),(450,![40,-22,-12,15,0,26,-9,-19,11,-28,-1,-25,-15]),(37518,![2,1,-1,-4,0,0,-4,2,-1,0,-1,0,-1]),(1277,![19,-3,-25,-40,24,-13,34,-25,37,20,-31,4,6])]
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
theorem conclusion : AffineWireTree.Solves t8591 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8591

namespace W113Vega13.C00.N8593
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8593
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8593.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x84b1f1054c,0x110101011002,[.raw 2 0x35ddd7f 8 0x136020133020204]⟩,⟨2,0x2f7f6caa24,0x110101012001,[.raw 2 0x35dddfd 8 0x13602012f020c04]⟩,⟨2,0xab63ae5906,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0xb47c19b6a6,0x1001010111002,[.raw 2 0x1f7757f 8 0x12d020304013102]⟩,⟨2,0x142c9765c8,0x1001010100112,[.raw 2 0x1f777d7 8 0x133020204013602]⟩,⟨2,0x9096409ee6,0x1001010102110,[.raw 2 0x1f777d7 8 0x12f020c04013602]⟩,⟨2,0x1da5a8a02c,0x110101001112,[.raw 2 0x35ddf57 8 0x131020304012d02]⟩,⟨2,0x294e205a4,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0xda1f9beae,0x1011010200111,[.raw 2 0x1d77fd5 21 0x530052d052b021d0216041502140a0c0f11013202]⟩,⟨2,0x1d12452c6e,0x1011010201111,[.raw 2 0x1d77f55 22 0x12a01290128012701261421141a461601af11013502]⟩,⟨2,0x50aefd2722,0x210010000111,[.raw 2 0x3df7fd5 10 0x130020132020c020906]⟩,⟨2,0x28b22d7052,0x1210010000111,[.raw 2 0x1df7fd5 10 0x130020c040132020904]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8593.length) := [(0xc175ecbddc,0,52),(0x3074a2224d8,1,24),(0x2a670096eec,1,47),(0x38ab206d5b6,2,53),(0x16954193e4e0,3,12),(0xbe859af0332,3,52),(0x9ae56c824,6,20),(0x836d2d3214,6,21),(0x300650df544,6,36),(0x14890f0fd32,6,46),(0x1dfcb538458,6,49),(0x53b408faf68,12,13),(0x8b3925d9a0,12,24),(0x1bb377cec48,12,26),(0x39b63147da8,12,29),(0x6519fcd85b0,12,33),(0x126a97c04b4e,12,43),(0x6850ffe9d96,12,52),(0xce5d55a61e,12,54),(0x3b97542b9c,13,29),(0x18593e479c8,13,47),(0xfb66228764,14,14),(0x7e2f38bbb4,14,20),(0x5b4d22ef28,14,29),(0x4bd062c4e90,14,36),(0xbb4a6ec3e,14,44),(0x3214bf39fc,14,48),(0x8c626bc0b2,14,51),(0x4f45921adc,17,45),(0x16fcde85362,17,53),(0x317e1fb730,20,24),(0x2f52d5e2ca,20,48),(0x2f6f06be0,21,38),(0x562555424,22,24),(0x8182e532e8,22,48),(0x7b8189c25c,22,52),(0x115ca377e32,22,53),(0x19e8087808c,23,52),(0x1368fdc3950,24,36),(0xf005b217c,24,39),(0x546ffc86fe,24,46),(0x23b0d0ee968,24,49),(0x1b5fed3c2f4,24,50),(0x1887f4940cc,24,51),(0x17a98f0910a,24,52),(0x157acd74178,24,54),(0x8c421d6900,29,29),(0x11196abdac6,29,47),(0xdca138a21a,29,53),(0x14d02730dac,31,36),(0x59bf51e7ee,31,48),(0x440e9d9dd6,31,52),(0xcd8aa7baf4,32,46),(0x658a14c180,32,47),(0x975e5e240,32,51),(0x7b60085f9e,32,53),(0x123024127d0,33,47),(0x5a67ff9968,33,50),(0x62a8d0b442,33,51),(0x35863131fa,33,53),(0x4ecf025a7a6,35,45),(0x6bcfb04b0,36,38),(0x550c11a0a06,36,49),(0x3b888e491fe,36,54),(0x1df38e3bc,39,49),(0x5ab19afe262,43,47),(0x1aaa27d4882,45,45),(0x2150afed613,45,53),(0x3028d6403e7,46,52),(0x66592c25e4,47,47),(0x2a9d3e37f72,47,48),(0x26b96e8fa4a,47,52),(0x8bae0c5983,47,53),(0x4c9b3fdee,48,51),(0x66d69ef4fde,48,54),(0x37942114f27,49,52),(0x38fdd43375b,50,54),(0x22a677cc9df,51,52),(0x1cd16ed1153,53,54),(0x5fcdb47eb21,54,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 65
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t8593 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8593

namespace W113Vega13.C00.N8595
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8595
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8595.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x1cb0eda,0x1001010110002,[.raw 2 0x1f775ff 10 0x12d0201370131012f06]⟩,⟨2,0xc0ef507,0x1001010111002,[.raw 2 0x1f7757f 10 0x137012f012d06013102]⟩,⟨2,0xaab5b0a,0x1001010200110,[.raw 2 0x1f77fd7 21 0x136020537053205300a240220041c021902160f11]⟩,⟨2,0x5b25f58,0x200100111100,[.raw 2 0x3fdf55f 10 0x12b0201370136012c06]⟩,⟨2,0x150942e,0x100100211100,[.raw 2 0x37dfd5f 12 0x12b02013401330131020608]⟩,⟨2,0x3dae034,0x1200100111100,[.raw 2 0x1fdf55f 10 0x1370136012b06012c02]⟩,⟨2,0x80e9587,0x110101211001,[.raw 2 0x35ddd7d 21 0x537053205300a240220041c021902160f11013602]⟩,⟨2,0x1b4e1d1,0x1210010000111,[.raw 2 0x1df7fd5 12 0x13701360130060132020904]⟩,⟨2,0x6f67bf1,0x210010000111,[.raw 2 0x3df7fd5 12 0x13002013701360132020908]⟩,⟨2,0x40ab409,0x110101001112,[.raw 2 0x35ddf57 10 0x1370131012f06012d02]⟩,⟨2,0x2bcdcc,0x1011010200111,[.raw 2 0x1d77fd5 19 0x5360531052d021d04160215020f0f0f013202]⟩,⟨2,0x3402e64,0x1011010201111,[.raw 2 0x1d77f55 22 0x12a01290128012701261421141a461601af11013502]⟩,⟨2,0x6f3d7,0x110101201110,[.raw 2 0x35ddf57 10 0x12e0206020106012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8595.length) := [(32103,0,0),(64502,0,1),(64609,0,2),(64451,0,3),(64205,0,4),(64284,0,5),(64648,0,6),(64763,0,7),(64777,0,8),(64725,0,9),(64548,0,10),(64777,0,11),(64453,0,12),(0x38d5bf0c,0,55),(32267,1,1),(64568,1,2),(64144,1,3),(63682,1,4),(63998,1,5),(65424,1,6),(64967,1,7),(65482,1,8),(64659,1,9),(64976,1,10),(64451,1,11),(63683,1,12),(0x3894ea63,1,24),(0xfce4658,1,47),(31983,2,2),(64420,2,3),(64485,2,4),(64948,2,5),(65523,2,6),(64017,2,7),(64335,2,8),(65121,2,9),(63507,2,10),(64495,2,11),(64982,2,12),(0xd13b39f6,2,36),(0xb2cc153,2,53),(32426,3,3),(64598,3,4),(64797,3,5),(64441,3,6),(64863,3,7),(64253,3,8),(64488,3,9),(64549,3,10),(64247,3,11),(65059,3,12),(0x3e19a9c1,3,43),(31704,4,4),(63934,4,5),(64896,4,6),(66062,4,7),(65276,4,8),(64877,4,9),(65293,4,10),(64340,4,11),(64362,4,12),(0x4704c2f3,4,55),(31798,5,5),(63616,5,6),(66005,5,7),(64774,5,8),(64300,5,9),(65913,5,10),(64740,5,11),(64573,5,12),(31447,6,6),(64277,6,7),(64517,6,8),(63924,6,9),(65520,6,10),(65184,6,11),(64160,6,12),(0x9d587fd,6,17),(0x1a30a52,6,29),(0x382b6035,6,45),(0x29ba6258,6,46),(0x27f17574,6,52),(0x2818e0e,6,53),(31344,7,7),(62925,7,8),(64686,7,9),(62664,7,10),(64588,7,11),(66035,7,12),(31937,8,8),(64854,8,9),(63287,8,10),(65179,8,11),(64919,8,12),(31836,9,9),(65506,9,10),(64222,9,11),(63659,9,12),(0x55e5379c,9,53),(30975,10,10),(64867,10,11),(66050,10,12),(31978,11,11),(63332,11,12),(32234,12,12),(0x320dd281,12,24),(0x357f057a,12,33),(0x11e9a4f0,12,47),(0x2471c05,12,52),(0x3f99725,13,22),(0x6cd253c,14,29),(0x5cc6043,14,31),(0x1ba8e784,14,36),(0xed23400,14,44),(0x386f6f2,14,48),(0xd50a44e,14,51),(0x578029e,16,47),(0x931aa21,17,53),(0x1f88cad3,18,52),(0x115025,20,33),(0x14a07ae,21,52),(0x2a62912,21,53),(0xbfbb4c8,22,48),(0x1d7d5a43,22,52),(0xac7d006,22,53),(0x178d680,23,29),(0x78e79b4,24,29),(0x2abb75d4,24,35),(0x104a65b,24,39),(0x1655c340,24,46),(0xa8d219c,24,47),(0xa0fe26c,24,50),(0x160ffae6,24,51),(0x72867f,24,54),(0x11ff536,26,55),(0x86ce612,28,55),(0x512ce4a,29,29),(0x1321612,29,33),(0x824b45d,29,44),(0x4f3db81,29,45),(0x74c93f1,31,55),(0x64e09f5,32,53),(0x1819a735,32,55),(0x117f169,33,39),(0x15437e0,33,51),(0xe3d9b19,33,52),(0x12f6ae95,34,55),(0x21cbba9a,36,45),(0x557d5a3f,36,47),(0x17f4044,38,46),(0x3d7e538,40,55),(0xdcb8885,43,55),(0x119e0940,45,51),(0x113674c3,45,53),(0x1bdeb39,45,55),(0x3d6d0f5,47,47),(0x56749ac9,47,48),(0x4456e9ba,47,52),(0x1a8e83a2,48,49),(0x6125d191,48,55),(0xaaea59c,49,52),(0x20cdadc8,51,52)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x2786c71,![1,-3,-1,0,-3,0,3,4,3,0,3,-3,-3]),(32020,![6,-29,-6,-1,-33,-3,28,40,32,1,27,-28,-28]),(47848,![9,-2,-3,0,32,40,15,-23,-1,-28,-8,-35,-28]),(47281,![8,7,23,3,10,-13,-40,5,3,-23,34,-2,-16]),(0x114be6,![8,28,3,-26,-7,-22,17,-26,21,6,-5,21,-40]),(0x11ed7b,![12,11,-14,0,19,25,5,-39,-23,13,-40,2,20]),(0x3606bc,![6,-23,-15,0,9,17,-7,-3,-4,-7,-2,7,-40])]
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
theorem conclusion : AffineWireTree.Solves t8595 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8595

namespace W113Vega13.C00.N8598
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8598
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8598.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x15b149492be7ea7d9d2f5e36,0x110101000112,[.raw 2 0x35ddfd7 8 0x13102012d020304]⟩,⟨2,0x4ae48b279aed508856106ca,0x110101001112,[.raw 2 0x35ddf57 8 0x131020304012d02]⟩,⟨2,0xd8f211b294648742831fc26,0x210010000111,[.raw 2 0x3df7fd5 27 0x1300205390f380f340f3319320a2c041d061808120a11020d3717]⟩,⟨2,0xa9fb2ec473f88c78d462490,0x1210010000111,[.raw 2 0x1df7fd5 10 0x130020c040132020904]⟩,⟨2,0x17e225a1a160217824135480,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x5d72e2388a244a3ca1c4f20,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x8e5ef7eaf4666d464abfb68,0x1001010110002,[.raw 2 0x1f775ff 8 0x12d020131020304]⟩,⟨2,0x18718cfd4ff4232f5fb9e728,0x1001010111002,[.raw 2 0x1f7757f 8 0x12d020304013102]⟩,⟨2,0x1222cb7fc977da10dbbfff84,0x1011010200111,[.raw 2 0x1d77fd5 19 0x5360531052d021d04160215020f0f0f013202]⟩,⟨2,0xb73f84024800b662322b7a,0x110101211100,[.raw 2 0x35ddd5f 22 0x12a012901280127012614214620141a01af11013302]⟩,⟨2,0xd6126b34a8e650a39362ff4,0x110101211001,[.raw 2 0x35ddd7d 12 0x13401320131020008013602]⟩,⟨2,0x273af6fea7cd68ac0356958,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8598.length) := [(0x3ed61b6c1b468604a6f4edd18,2,36),(0x2e7109b5fdbb1cc960a77192,2,48),(0x95840e32eee51a3e7ab3113e,2,51),(0x4e9a51472580a54a3c6337da,2,55),(0x1f1899aac9705f7099e72484,3,14),(0x48c2bbd064023ac31cb887c0,3,15),(0x20b5da843934e2ab5a6ed4f4,3,18),(0x525770c4a26bfa948a45554,3,33),(0xe94bc53482f6364fb3ab72,3,40),(0x241195398c7d7577408b7a67c,3,45),(0x7c73c71d68e13f1ddb49208,6,29),(0x91353f8c127ca1ec743470e6,6,46),(0x286bd661a5507c09ab9a5d65a,12,45),(0xda938e78084be98c9774da0,13,22),(0x2d5b453b2a0262e0b443649c,14,29),(0x8d831a1868d151a754c5984,14,36),(0x2893a482ddcc2c4574f6aafe,14,48),(0x3fbfb55297bd080e0bb3a5e2,14,56),(0x3e545f8e7822acda35f204e,16,52),(0x1a3de7c62075df914ed5e14c,17,36),(0x20ac5663b94cac1fa339d89c,17,50),(0xc421ca331c1b3b5b937d92,18,45),(0x28e86710c3f5ae99ceac9320,18,52),(0x11f64599994e74032147da58,20,57),(0x24a02a59d6c1a3d70029614,21,24),(0x53ed29a3840930e0ba59b20,21,57),(0x6daf9e4912c51aeef4e79bc,22,24),(0x1e62b0fa82b9ed53eeceb24,22,31),(0x382ca8671576eb11b95e3d30,22,36),(0x44ca3dd28abfcaf12e47c6a2,22,48),(0x619ff3aadc768c7f5405fba6,22,52),(0x17926d70e1326c95e28b729a,22,53),(0x2921140fae711af875d3837e,22,55),(0x337fb8c3877a3907d491d48,22,57),(0xd712b7e74305d4b2f09e378,23,29),(0x283f2058527d51fedde37af0,23,52),(0x25111217a21c98e01c8f24a8,24,29),(0x8554126c10cfdadab8c8ed20,24,35),(0x4c16261a38e048c3c3c65288,24,46),(0x14cf992e401f04352e3f4f54,24,47),(0x5f0521861052b5fd73ab690,24,51),(0x379159caa3eb186d4b0096b2,24,55),(0x808c3005c01c96994ef7f704,24,57),(0x152a0b0a7e022b5d88be7dec,26,52),(0xca7b501b5ed04b63a0f4ee,27,57),(0x70a028f7b0ba39c339e3578,29,32),(0x1c3966a2b27a0a35d35e1640,29,33),(0x3a3579e5014234368abec984,29,45),(0x4f5a238b08b8f0e66063ac9e,29,49),(0xd43afb9cb847c72d8750f4a,31,52),(0x15e882819cf6380686c9a536,31,57),(0xbff7814b96972641c480e9c,32,46),(0xe0348f37340a75b51d90c60,33,44),(0x347bb2e7674d026b70b8a614,33,46),(0x1a6fd1201ac68001316a00cc,33,48),(0x3edb8e3a29747bdee365043c,33,50),(0x3553a94dad7ea24c1eaf42a0,33,51),(0x6a51a50041bc9e23656c3870,33,52),(0x882a2f4ccfee08017ab60f10,33,56),(0x39462b501060dcbc50b31af,38,57),(0x84cc3c897a9a2dbe65ecc908,45,50),(0x17ea092f14e25b511b695e44,45,56),(0x19972c0c46b579551554295a,46,52),(0x269e1fba50a06df0f9898108,46,57),(0x45cbc15b406caf529a11e3ed,47,52),(0xd3f2674296331eeef76ad67,47,57),(0x6166e002b3ba5e9e155d0c1b,50,52),(0x2f2e1fb62194678cc453ab28,51,52),(0xdf6220a3ea2fa5540e24ffe,56,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x14a705ff347b03d2bf184628,![3,3,2,0,-2,-2,0,3,-2,-1,1,-2,4]),(0x60d75837c7571f35601ebf4,![4,2,-3,0,3,-2,0,0,-1,2,2,-1,-4]),(0x222579e77fa16224c5d00e38,![1,-2,0,0,-2,-2,0,4,2,-1,2,0,-1]),(0xecdc4e0159891f311f300,![20,24,3,0,-1,-36,8,21,-9,40,-11,-4,30]),(0x2bb1db97ad74a310ff9d9998,![1,0,-2,-4,1,0,0,0,-1,0,2,0,-1]),(0x585a9605a40e3fcf8ee08,![2,-1,11,0,17,-8,-33,-27,-25,9,-17,40,19]),(0x735830c714fcd0c24c13a10,![1,2,-1,0,0,0,1,0,0,2,-2,-2,4]),(0x3660f26c5f8bc4be5d3cb88,![2,-3,-2,0,1,0,0,0,1,-4,4,2,-2])]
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
theorem conclusion : AffineWireTree.Solves t8598 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8598

namespace W113Vega13.C00.N8600
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8600
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8600.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x29345d2eaa87e0ce9050,0x110101000112,[.raw 2 0x35ddfd7 10 0x1310201390138012d06]⟩,⟨2,0x1f97cfec3e043cfd58d8,0x200100111100,[.raw 2 0x3fdf55f 10 0x12b020138012d012c06]⟩,⟨2,0x1751aae9a8a53090f7f8,0x110101001112,[.raw 2 0x35ddf57 10 0x1390138013106012d02]⟩,⟨2,0x17f80d1535df6b0ee748,0x1200100111100,[.raw 2 0x1fdf55f 10 0x138012d012b06012c02]⟩,⟨2,0xcaa1e2f29f83faff9f0,0x1001010200110,[.raw 2 0x1f77fd7 12 0x13602013401320131020008]⟩,⟨2,0x3b235731bb3b477bf620,0x1001010111002,[.raw 2 0x1f7757f 10 0x1390138012d06013102]⟩,⟨2,0x1dabe1023ab790c41a40,0x1011010200111,[.raw 2 0x1d77fd5 19 0x5360531052d021d04160215020f0f0f013202]⟩,⟨2,0xfef4c140fba88888e88,0x110101211001,[.raw 2 0x35ddd7d 12 0x13401320131020008013602]⟩,⟨2,0x22d40606ca29c89d9420,0x1211011000011,[.raw 2 0x1d75ff5 10 0x138012d012c06012b02]⟩,⟨2,0x33dd0fdef13820e47b8,0x210010000111,[.raw 2 0x3df7fd5 27 0x13002143805350f340f3314320a2c041d061808120a11020d3717]⟩,⟨2,0x2a5a7bdb83ce99e28590,0x1210010000111,[.raw 2 0x1df7fd5 27 0x1380130012d06053a0a32052f052e052c041d0218021202111413]⟩,⟨2,0x1d7d45868ab0aab4edb0,0x110101011120,[.raw 2 0x35ddd5f 23 0x53a0a3805370535053405300621021d02180f13013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8600.length) := [(0x76c7bc34c517fe3bbc0c0,2,51),(0xcf8df587e50e788b7f08,2,55),(0x3a3659243ba318236448,9,48),(0x692e9a9a7f0cca927e90,14,29),(0x16b250a462df367a6fc10,14,36),(0x7fb85c071ba893660f10,14,48),(0x1ebd34a5e669fb3d2dc0,14,52),(0x5551be4939d46fbe7d88,14,57),(0x18b1be57aab0df4ac688,15,56),(0xd4e8b5846e549bef668,17,51),(0x14a1e32ed1b86f327410,17,53),(0x293b38ad3c4c7f79fe8,17,55),(0x42f185ec07ef22c66a0,18,45),(0x31ab90f1076517ffdc40,18,52),(0xae526f6100193392f10,21,29),(0x4c6d718ba8aef7604ed2,21,56),(0x7f8b3c5866113047bc00,22,36),(0xf64686e4bda4d4fd01a8,22,48),(0x60d8f5180fb3d060cd60,22,52),(0x41ff07640def3fab83d8,22,53),(0x9f2fb975470cc0d312da,22,56),(0x12b49a365f661a04c250,23,29),(0x1e66de19ead66b1a618,23,46),(0x3fe362bdbef898a4658,23,52),(0x1d66f8cb2f9b4fa198c0,24,29),(0x2d0421af852c54c52690,24,33),(0x854ad83152fdd323fb10,24,35),(0x8309811a563a27acd390,24,46),(0xceec02e770a69803548,24,49),(0x2dd35d478fd9a4b035c0,24,54),(0x276e89a8d99cf0d8ac78,24,55),(0x965500533a545b5a5a9a,24,56),(0x8db306ffffcfd7662d50,25,52),(0x4a64b2a870807ac084cc,26,52),(0xae7dedd74fe2a18cdfa,26,56),(0x55c231bceeb1fb22570,27,29),(0x179653f3d11892ec5030,29,29),(0x10ba8d5cf30fd17a8a10,29,32),(0x2e6150a6f71b661b0c60,29,33),(0x13b4054b458be6357b8,29,38),(0xe115c6f1d21a4eba258,29,45),(0xb6a7d29a7be2baf868c8,29,49),(0x2eb67d9c7ea6566b01f0,29,57),(0x54a346e4d246375daed0,29,58),(0x39e634933dbd49c02908,31,52),(0x32ab1c85ff92d9be7936,31,56),(0xf6f89946623303a5a60,32,56),(0x281548e1ee520d92acb0,32,57),(0xc78aca86fe0005aadfa0,33,36),(0x24700d30f2979d5504e8,33,43),(0x41f683ea9563a747a6e8,33,46),(0x1cc343f58ddd59951220,33,47),(0x41215b84fe88d5054138,33,48),(0x8c68ec614d3657c64170,33,50),(0x8814687217bd758f7df4,33,52),(0x110262d8f57eb1694459c,33,56),(0x1015f25139212bd08740,33,57),(0x5693cb1353472e633008,36,46),(0x1be35c9008c814a8554,38,46),(0x2c4ea9caa31986ab6a7b,38,56),(0x11165cd216f3cda5d9ac,40,57),(0xa1f03ec1bd676f420744,45,50),(0xd48933c7c0757dc44a98,45,51),(0x4aa2cc839e7ed8766410,45,53),(0x1cdfcbad7d66f146d4918,45,56),(0x11cb8c88c64c31a0771ec,45,58),(0xf8e4df5b2586cf2be53c,46,58),(0x139d9d6942fbcd5300ca,47,52),(0xc1e90b50f35f5e688379,48,56),(0xbf9cbbeae9df35427fb4,49,57),(0x104416d7f2634a22db718,51,52),(0x3400f276ac621da632a8,51,58),(0x21285394e87cec3e20564,52,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0xc2721a7ad89c34e61e0,![4,4,0,2,-2,-2,0,2,-4,0,1,-1,1]),(0x8df78bf6718a43979bd0,![2,3,-1,-1,-2,-2,1,2,-2,2,-1,-1,4]),(0x1653eee0fcd3decce960,![4,-2,0,0,3,-2,-2,1,1,-4,1,1,3]),(0xe6e1087b1291a091920,![0,2,3,0,0,-4,-1,3,-2,3,0,0,0]),(0x4a6a279cf3860b5c9240,![0,2,-1,2,2,1,0,-4,-2,0,-3,1,1]),(0x90c2d8adcd0c7359610,![2,-3,0,2,1,-2,0,1,-1,0,-1,4,0])]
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
theorem conclusion : AffineWireTree.Solves t8600 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8600

namespace W113Vega13.C00.N8601
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8601
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8601.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x7c2d961e5dc,0x110101001112,[.raw 2 0x35ddf57 10 0x1390138013106012d02]⟩,⟨2,0x37b2708d78c,0x200100111100,[.raw 2 0x3fdf55f 10 0x12b020138012d012c06]⟩,⟨2,0x25ee2e8bdb4,0x110101000112,[.raw 2 0x35ddfd7 10 0x1310201390138012d06]⟩,⟨2,0x5104c2b6802,0x1200100111100,[.raw 2 0x1fdf55f 10 0x138012d012b06012c02]⟩,⟨2,0x2d16e51c076,0x1210010000111,[.raw 2 0x1df7fd5 12 0x1380130012d060132020904]⟩,⟨2,0x22e084a4d7a,0x210010000111,[.raw 2 0x3df7fd5 27 0x13002143805350f340f3314320a2c041d061808120a11020d3717]⟩,⟨2,0xc34cae833d6,0x1001010111002,[.raw 2 0x1f7757f 10 0x1390138012d06013102]⟩,⟨2,0x50bd418b990,0x1011010200111,[.raw 2 0x1d77fd5 24 0x373a3736372d012a201d0a1a36163615200f028e13013202]⟩,⟨2,0x1c089d02cee,0x1211011000011,[.raw 2 0x1d75ff5 10 0x138012d012c06012b02]⟩,⟨2,0x2e14615d656,0x110101211100,[.raw 2 0x35ddd5f 22 0x12a012901280127012614214620141a01af11013302]⟩,⟨2,0x2c81478956e,0x110101211001,[.raw 2 0x35ddd7d 12 0x13401320131020008013602]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8601.length) := [(0x268b69935588,2,36),(0x10e550662100,2,50),(0x73f88dad0652,2,51),(0x482f222c1dd6,2,53),(0x1c4023376746,2,55),(0xea93fc30dd8,3,32),(0x117abbadff218,3,45),(0x44172e3c5ea4,3,48),(0x1507f36de6dd4,3,56),(0x6c202303e6de,3,57),(0x252ad6e55ecc,6,29),(0xd0bde73b774,6,58),(0x2198b9152282,10,58),(0xafd7282ed0a6,12,45),(0x71d4af3def50,12,56),(0x6bfa424250c,13,22),(0x48f07a0e38c,14,24),(0xe6bd6224828,14,29),(0x2d04fcb4fe0,14,36),(0xf17921d3a90,14,48),(0x266b66126570,14,56),(0x9839fa2608a,14,58),(0x2d027dc10a8,17,24),(0x95d000c58d0,17,36),(0x546e6ba22a,17,47),(0x36986563e54,17,50),(0x1b9e30b4b098,17,53),(0xa368a51b656,17,57),(0x10be29d19d02,18,52),(0x6473456bd10,21,52),(0xaa1204efd48,22,24),(0xb3061daf8f8,22,36),(0x1265c20941da,22,48),(0xe1e4a1d4444,22,52),(0x8f14ea44262,22,55),(0x805cc37859c,22,56),(0x2aa935b7f44,23,45),(0x12eb95e6b2,23,56),(0x15b8143f9bc,23,58),(0xa921e50aa70,24,29),(0x13a44fc5054c,24,35),(0x1487a58865b2,24,46),(0x131d7c08929a,24,55),(0x414d799885be,24,56),(0xd111705465c,24,58),(0xa9e1f548ce8,25,45),(0x11912a578de4,25,52),(0x1226405bad20,26,56),(0x4d09b664330,29,29),(0x1ba3c720d54,29,33),(0x546c54bb548,29,49),(0x63627a6c9c2,31,52),(0x92581147f02,31,56),(0x1b13c7e87be8,32,52),(0x307fba32c640,32,56),(0x122b420d8eda,32,58),(0x9813633080,33,40),(0x7ec6c57686c,33,44),(0x79b21a83950,33,46),(0x8ad0e608588,33,50),(0x36b30a64e12,33,51),(0xd31f3e33e74,33,52),(0x4182c2a9be2,33,53),(0x8cd1a4246b0,33,56),(0x19020e29a300,33,58),(0x15c9942f7d62,43,52),(0x3194b661bdff,43,57),(0x8ae94aa857f,45,51),(0x17f8dcce071,45,52),(0x36e772e40c1,46,57),(0x1762f9c49be,48,52),(0x109135c7356d,48,56),(0x15a72e1bcd81,50,52),(0x164c72c18cc8,51,52),(0x33c6b2d78122,52,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x10f22a06f40,![1,-2,-1,0,-1,-2,-1,1,-1,2,-1,4,2]),(0xaf47db1b760,![0,3,0,0,2,1,-1,-4,-2,0,-2,0,2]),(0x8efa8ca6e8,![3,0,1,1,1,-4,0,2,-1,2,-2,2,4])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 69
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t8601 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8601

namespace W113Vega13.C00.N8603
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8603
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8603.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x31845,0x1001010111002,[.raw 2 0x1f7757f 8 0x12d020304013102]⟩,⟨2,0x31583,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,4725,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x1a43d,0x110101000112,[.raw 2 0x35ddfd7 8 0x13102012d020304]⟩,⟨2,0x2c451,0x1001010200110,[.raw 2 0x1f77fd7 12 0x13602013401320131020008]⟩,⟨2,0x18aed,0x1010200110,[.raw 2 0x3f77fd7 14 0x13702013401320131020c02000a]⟩,⟨2,0x265b1,0x210010000111,[.raw 2 0x3df7fd5 10 0x130020132020c020906]⟩,⟨2,13910,0x1210010000111,[.raw 2 0x1df7fd5 10 0x130020c040132020904]⟩,⟨2,15846,0x1011011200011,[.raw 2 0x1d75ff5 12 0x13401330131020608012b02]⟩,⟨2,13468,0x1110101211001,[.raw 2 0x15ddd7d 14 0x13401320131020c02000a013702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8603.length) := [(314,0,0),(3536,0,1),(3543,0,2),(2566,0,3),(4391,0,4),(3434,0,5),(4671,0,6),(1898,0,7),(4999,0,8),(4402,0,9),(2828,0,10),(2297,0,11),(3159,0,12),(1257,1,1),(2593,1,2),(2404,1,3),(3371,1,4),(2922,1,5),(3477,1,6),(3250,1,7),(3627,1,8),(3194,1,9),(3494,1,10),(3787,1,11),(3141,1,12),(154,1,24),(1548,2,2),(3278,2,3),(3126,2,4),(3009,2,5),(3266,2,6),(3800,2,7),(3286,2,8),(2714,2,9),(3679,2,10),(3356,2,11),(3203,2,12),(0x1e17b7,2,36),(0x336c61,3,3),(3870,3,4),(3335,3,5),(4022,3,6),(3351,3,7),(3994,3,8),(2979,3,9),(3483,3,10),(2606,3,11),(3252,3,12),(69418,3,18),(92742,3,23),(0x6dddd,3,32),(0x24ac73,3,45),(0xe301b,3,52),(1361,4,4),(3505,4,5),(2324,4,6),(3527,4,7),(2069,4,8),(2602,4,9),(3051,4,10),(3302,4,11),(3198,4,12),(1766,5,5),(3253,5,6),(3133,5,7),(3099,5,8),(3001,5,9),(3110,5,10),(2953,5,11),(3268,5,12),(1148,6,6),(3921,6,7),(1788,6,8),(2595,6,9),(3279,6,10),(3436,6,11),(3214,6,12),(0x1bb9e,6,46),(1717,7,7),(3836,7,8),(3438,7,9),(3422,7,10),(2481,7,11),(3250,7,12),(829,8,8),(2534,8,9),(3183,8,10),(3860,8,11),(3200,8,12),(1584,9,9),(3176,9,10),(4045,9,11),(3257,9,12),(1644,10,10),(2939,10,11),(3206,10,12),(1710,11,11),(3218,11,12),(1643,12,12),(1608,12,13),(0xdac07,12,17),(18679,12,24),(75331,12,26),(0xe7750,12,33),(56849,12,38),(0x38832,12,43),(16083,13,29),(0x2cbe0,14,29),(0xd62ff,14,36),(1968,14,39),(38226,14,44),(80767,14,48),(0x4fa63,14,51),(0x1eb76,17,52),(62592,17,53),(0x481c0,18,52),(0x59321,22,52),(10330,24,29),(0x2988e,24,36),(11638,24,39),(0x426ae,24,46),(0x194478,24,49),(0x80ebc,24,50),(0xd20f7,24,51),(0xcec79,24,52),(42859,24,53),(0x46a95,26,52),(91386,29,29),(694,29,40),(0x294ea,29,53),(72464,32,36),(54055,32,46),(35052,32,50),(12801,33,39),(0x23eb9,33,46),(0x1a5a4,33,53),(0x7ccd7,35,52),(0x8eb8c,36,46),(0x164bec,36,56),(0xb13bd,36,57),(23706,38,46),(41765,39,57),(8485,40,57),(0x8fb51,45,50),(0xd294a,46,48),(75628,46,52),(0x209f6f,46,53),(0x2d052,47,52),(0x1da23,48,48),(0x3376b,48,49),(0x49c14,48,51),(0x178601,48,57),(0x7b86a,50,56),(0x442ae,50,57),(55047,51,56),(0x81c37,52,56),(0x5c059,53,56),(0xa5112,53,57),(0x330f7,54,55),(50436,55,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(426,![1,6,-30,-36,8,-4,27,-1,-12,40,-11,-2,0]),(13584,![4,-4,-2,0,0,2,2,-1,1,-1,0,-1,0]),(1794,![4,-3,-1,-7,-8,-25,5,21,13,-3,40,-1,0]),(36,![39,15,7,26,-30,-2,-34,19,-40,-16,1,10,0]),(478,![12,6,-16,-40,6,4,-21,-6,-8,9,4,3,0]),(274,![24,5,-1,-4,-34,-34,-18,15,-1,9,12,40,0]),(0x2dd82,![3,-4,-3,0,1,0,3,-2,1,0,3,1,0]),(80,![11,-16,16,39,-9,-1,4,40,-14,-28,19,-22,0]),(581,![40,-28,-18,-2,-9,-7,-8,21,-10,-20,13,20,0]),(517,![24,-13,-26,19,13,26,9,-40,7,8,-25,1,0]),(16136,![0,0,2,2,1,1,0,2,1,-4,-3,-3,0])]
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
theorem conclusion : AffineWireTree.Solves t8603 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8603

namespace W113Vega13.C00.N8605
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8605
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8605.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x200d1,0x1001010110002,[.raw 2 0x1f775ff 8 0x12d020131020304]⟩,⟨2,74975,0x1001010111002,[.raw 2 0x1f7757f 8 0x12d020304013102]⟩,⟨2,0x38818,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,477,0x1200100110100,[.raw 2 0x1fdf5df 17 0x13a01390136012b040c020b012c020304]⟩,⟨2,72246,0x110101010201,[.raw 2 0x35dddfd 8 0x13a02012f020c04]⟩,⟨2,46124,0x110101011201,[.raw 2 0x35ddd7d 8 0x13a020304013602]⟩,⟨2,34726,0x110101010102,[.raw 2 0x35ddddf 8 0x13a020133020304]⟩,⟨2,88971,0x210010000111,[.raw 2 0x3df7fd5 10 0x130020132020c020906]⟩,⟨2,86457,0x1001010200110,[.raw 2 0x1f77fd7 12 0x13602013401320131020008]⟩,⟨2,89978,0x110101000112,[.raw 2 0x35ddfd7 8 0x13102012d020304]⟩,⟨2,44755,0x110101001112,[.raw 2 0x35ddf57 8 0x131020304012d02]⟩,⟨2,11726,0x1001010100210,[.raw 2 0x1f777f7 8 0x13602013a020304]⟩,⟨2,44782,0x1010100210,[.raw 2 0x3f777f7 10 0x13702013a020c020306]⟩,⟨2,42053,0x1011010200111,[.raw 2 0x1d77fd5 27 0x373a053937360530052d0229021d2e16041502140a0c7d17013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8605.length) := [(11620,0,0),(22781,0,1),(21054,0,2),(21971,0,3),(22182,0,4),(21157,0,5),(21548,0,6),(22266,0,7),(20913,0,8),(22472,0,9),(21143,0,10),(21872,0,11),(21838,0,12),(11804,1,1),(21169,1,2),(21844,1,3),(21831,1,4),(20634,1,5),(21171,1,6),(22569,1,7),(21008,1,8),(23069,1,9),(21538,1,10),(21861,1,11),(21926,1,12),(11245,2,2),(21815,2,3),(21463,2,4),(22663,2,5),(21619,2,6),(21922,2,7),(22172,2,8),(21439,2,9),(22371,2,10),(21684,2,11),(21965,2,12),(10916,3,3),(21898,3,4),(21853,3,5),(21920,3,6),(21875,3,7),(21877,3,8),(21894,3,9),(21896,3,10),(21895,3,11),(21882,3,12),(0x42cb3,3,13),(62845,3,14),(21685,3,31),(0x89713,3,33),(0x15e554,3,36),(0x24f39,3,38),(1154,3,40),(0x13c535,3,58),(11094,4,4),(21701,4,5),(22237,4,6),(21689,4,7),(21979,4,8),(21923,4,9),(21637,4,10),(22012,4,11),(21796,4,12),(11464,5,5),(21983,5,6),(21529,5,7),(22364,5,8),(20877,5,9),(22232,5,10),(21711,5,11),(21846,5,12),(11497,6,6),(21294,6,7),(22595,6,8),(21795,6,9),(21837,6,10),(22210,6,11),(21893,6,12),(0x6d41b,6,24),(0x11d40a,6,29),(58641,6,33),(0x6a967,6,46),(11126,7,7),(21351,7,8),(22108,7,9),(21789,7,10),(21754,7,11),(21863,7,12),(11406,8,8),(21488,8,9),(22258,8,10),(22026,8,11),(21898,8,12),(11321,9,9),(21565,9,10),(22007,9,11),(21848,9,12),(11138,10,10),(21833,10,11),(21884,10,12),(11013,11,11),(21882,11,12),(10941,12,12),(0xb0e5e,12,14),(0x9c6e5,12,17),(52737,12,23),(0x21431,12,24),(0x34f9c,12,26),(0x3c473,12,31),(0x12218e,12,33),(7767,12,38),(0x463f2,12,58),(22928,13,29),(0x198db,14,29),(9018,14,31),(0x3f0c2,14,36),(11545,14,39),(0x71fc1,14,49),(71185,17,36),(0x37878,17,57),(85073,18,50),(0x8a1f7,18,52),(1325,18,53),(0x304e6,18,57),(0x33b5e,21,57),(0x485c5,22,52),(72674,22,57),(35769,23,52),(0x1c529,24,35),(31025,24,39),(32649,24,44),(0x42364,24,46),(64550,24,48),(0xa4802,24,49),(0x21e56,24,51),(0x55176,24,52),(0x615b2,24,53),(0x239bf,25,52),(867,29,29),(2916,29,40),(35751,29,56),(0x76dd0,29,58),(21340,32,50),(67960,32,53),(67310,32,57),(6625,33,40),(0x76029,33,46),(0x5a59f,35,52),(0x1a675e,36,58),(12947,38,46),(23057,38,49),(36390,38,51),(16452,39,48),(0x371db,45,52),(62070,46,54),(0x9ea22,46,55),(0x2a605,50,58),(0x212a1,51,52),(0x2c667,51,58),(0x724f6,52,57),(0x2629f,56,57),(0x89322,57,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(57123,![1,2,0,0,-1,-1,-4,0,-2,2,-2,1,0]),(695,![14,18,-37,0,22,-36,40,-14,14,31,-14,19,0]),(0x1cd88,![4,-3,-2,0,2,2,2,-1,-2,-1,-3,0,0]),(232,![40,-31,-22,0,19,15,17,-7,-19,-12,-28,1,0]),(0x2fbe4,![2,-2,1,0,-2,-2,2,3,-1,-1,4,1,0]),(1322,![32,40,-14,0,-1,-26,-23,19,-30,22,-12,-3,0])]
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
theorem conclusion : AffineWireTree.Solves t8605 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8605

namespace W113Vega13.C00.N8606
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8606
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8606.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x3c3d00895e3e,0x1001010200110,[.raw 2 0x1f77fd7 12 0x13602013401320131020008]⟩,⟨2,0xc8266651c574,0x1001010110002,[.raw 2 0x1f775ff 8 0x12d020131020304]⟩,⟨2,0xecbaa3124ee2,0x110021000111,[.raw 2 0x35fdfd5 36 0x13002060405ee3a01af3901af340229172805bc245a21018c1d0492184617460d0d8b17]⟩,⟨2,0x393981b0aa6c,0x1210010000111,[.raw 2 0x1df7fd5 27 0x130020c04053a05380a32052e052c041d021804110a060a031415]⟩,⟨2,0x178fd518f40c,0x110201000111,[.raw 2 0x35fdfd5 34 0x1310205ee3a01af3901af340229172805bc245a21018c1d0492184617460d0d8b17]⟩,⟨2,0x142a64cbcd7ba,0x1001210111000,[.raw 2 0x1f7757f 34 0x5ee3a01af3901af340229172805bc245a21018c1d0492184617460d0d8b17013102]⟩,⟨2,0x1103dd238218e,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x780593c4d6b4,0x1011010200111,[.raw 2 0x1d77fd5 19 0x5360531052d021d04160215020f0f0f013202]⟩,⟨2,0xed24f08eb110,0x110101010121,[.raw 2 0x35ddddd 17 0x5390531042102180215020d0a0d013a02]⟩,⟨2,0x349a5d6ed29e,0x211010000111,[.raw 2 0x3d77fd5 29 0x53a0a381930052f0a2e052b0a1d061802160c0e140328170132020c04]⟩,⟨2,0x158212a74e94,0x1001010200111,[.raw 2 0x1f77fd5 12 0x13602000401340132013106]⟩,⟨2,0x705fbafd83ce,0x110101211100,[.raw 2 0x35ddd5f 22 0x12a012901280127012614214620141a01af11013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8606.length) := [(0x15a8d56aa96af2,2,58),(0x512dd5f59dd10,3,13),(0x841a92b89f08,3,14),(0x37a323cfa0b04,3,31),(0x4d6c6ce38f34,6,18),(0x6b96ddcf3f43a,6,46),(0x3203f8fb1e904,10,24),(0x4cb6c478f0aba,10,49),(0x2b8a7751dcc0c,12,13),(0x1a7c35d1f25b0,12,17),(0x8cd59f57fd8c8,12,26),(0x53f557d7354e4,12,33),(0x69efb04c8ccc,12,38),(0x4bf1bdac6e78,13,29),(0x95787e970030,14,14),(0x4ea2f7d0114c,14,24),(0x115c7ea29f970,14,29),(0xd2ff52ac4300,14,31),(0x13b1ed5757ca,14,38),(0x6a6d66613558,14,46),(0xe61490cfebe0,14,58),(0x3f3e5c1c7d48,17,32),(0x37ca3f203bfc,17,33),(0xd11c62ef7194,17,54),(0x3ed8d83f6e350,17,57),(0x1b7e90fb7ded0,17,58),(0xdc824753e088,18,33),(0x12571f8240140,18,45),(0x159d300d45688,18,52),(0x10e6ed7e89f30,20,24),(0x35b4b4928346,20,52),(0xb2784e964ebc,21,29),(0xddcc4e31874e,21,46),(0x3dd6b9141af4,21,55),(0x1648d13740134,21,57),(0xbf78783a1fb4,21,58),(0x62196bf5254c,22,25),(0xa65f806648c4,22,33),(0x1ea6306a24f54,22,36),(0x1dac04aef97fa,22,48),(0x1b471268589f8,22,52),(0xa8577d76258c,22,54),(0xa7bbf5220aa2,22,55),(0xc13767ee674e,22,57),(0x18fbab350bbe0,22,58),(0x8041c7d955e8,23,23),(0x3001b7cd43eca,23,52),(0x4b99c142072c,24,24),(0xd664f6d0724c,24,29),(0x2adb8b5abd3c6,24,46),(0xb32a941fc17a,24,48),(0x88508c533986,24,49),(0xc3485c490b70,24,54),(0x1e4d11e0b49d0,24,57),(0x35c4d9c02f20,25,29),(0x7273036154d8,29,29),(0x3ca8c1b2b6d0,29,32),(0x1ab118f88eb70,29,33),(0x19a3b742f8640,29,45),(0x8544d41de4fa,29,55),(0x4e9cda71adde,29,56),(0xd7bfb18a1b20,29,57),(0xc4af57af0a2c,32,32),(0x3e38a6b26c96,32,46),(0x2677a3f03f6ec,32,49),(0x4e9d53681e1c,33,33),(0x2059ba57c8ae2,33,46),(0x276e882f6aef8,33,57),(0xfc660d8a4e3e,33,58),(0xaee0a2e8cff24,36,49),(0x3ef15459fd6,38,46),(0x1344f5952cdc,42,52),(0xea8887175d72,45,45),(0x5e0fb41897678,46,48),(0x3af5278b0b4e0,46,52),(0xca10c22fd814,49,52),(0x7fd55b82599b,56,56),(0x42ab7cef59231,56,57),(0x4789b694cf910,56,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 73
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t8606 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8606

namespace W113Vega13.C00
open QuadraticCertificate FlatCases
theorem solve8606 : AffineWireTree.Solves t8606 goal := N8606.conclusion
theorem solve8605 : AffineWireTree.Solves t8605 goal := N8605.conclusion
theorem solve8604 : AffineWireTree.Solves t8604 goal := AffineWireTree.combine t8604 l8604 goal solve8605 solve8606
theorem solve8603 : AffineWireTree.Solves t8603 goal := N8603.conclusion
theorem solve8602 : AffineWireTree.Solves t8602 goal := AffineWireTree.combine t8602 l8602 goal solve8603 solve8604
theorem solve8601 : AffineWireTree.Solves t8601 goal := N8601.conclusion
theorem solve8600 : AffineWireTree.Solves t8600 goal := N8600.conclusion
theorem solve8599 : AffineWireTree.Solves t8599 goal := AffineWireTree.combine t8599 l8599 goal solve8600 solve8601
theorem solve8598 : AffineWireTree.Solves t8598 goal := N8598.conclusion
theorem solve8597 : AffineWireTree.Solves t8597 goal := AffineWireTree.combine t8597 l8597 goal solve8598 solve8599
theorem solve8596 : AffineWireTree.Solves t8596 goal := AffineWireTree.combine t8596 l8596 goal solve8597 solve8602
theorem solve8595 : AffineWireTree.Solves t8595 goal := N8595.conclusion
theorem solve8594 : AffineWireTree.Solves t8594 goal := AffineWireTree.combine t8594 l8594 goal solve8595 solve8596
theorem solve8593 : AffineWireTree.Solves t8593 goal := N8593.conclusion
theorem solve8592 : AffineWireTree.Solves t8592 goal := AffineWireTree.combine t8592 l8592 goal solve8593 solve8594
theorem solve8591 : AffineWireTree.Solves t8591 goal := N8591.conclusion
theorem solve8590 : AffineWireTree.Solves t8590 goal := N8590.conclusion
theorem solve8589 : AffineWireTree.Solves t8589 goal := AffineWireTree.combine t8589 l8589 goal solve8590 solve8591
theorem solve8588 : AffineWireTree.Solves t8588 goal := N8588.conclusion
theorem solve8587 : AffineWireTree.Solves t8587 goal := N8587.conclusion
theorem solve8586 : AffineWireTree.Solves t8586 goal := AffineWireTree.combine t8586 l8586 goal solve8587 solve8588
theorem solve8585 : AffineWireTree.Solves t8585 goal := AffineWireTree.combine t8585 l8585 goal solve8586 solve8589
theorem solve8584 : AffineWireTree.Solves t8584 goal := AffineWireTree.combine t8584 l8584 goal solve8585 solve8592
theorem solve8583 : AffineWireTree.Solves t8583 goal := N8583.conclusion
theorem solve8582 : AffineWireTree.Solves t8582 goal := N8582.conclusion
theorem solve8581 : AffineWireTree.Solves t8581 goal := AffineWireTree.combine t8581 l8581 goal solve8582 solve8583
theorem solve8580 : AffineWireTree.Solves t8580 goal := N8580.conclusion
theorem solve8579 : AffineWireTree.Solves t8579 goal := AffineWireTree.combine t8579 l8579 goal solve8580 solve8581
theorem solve8578 : AffineWireTree.Solves t8578 goal := N8578.conclusion
theorem solve8577 : AffineWireTree.Solves t8577 goal := AffineWireTree.combine t8577 l8577 goal solve8578 solve8579
theorem solve8576 : AffineWireTree.Solves t8576 goal := N8576.conclusion
theorem solve8575 : AffineWireTree.Solves t8575 goal := N8575.conclusion
theorem solve8574 : AffineWireTree.Solves t8574 goal := N8574.conclusion
theorem solve8573 : AffineWireTree.Solves t8573 goal := AffineWireTree.combine t8573 l8573 goal solve8574 solve8575
theorem solve8572 : AffineWireTree.Solves t8572 goal := N8572.conclusion
theorem solve8571 : AffineWireTree.Solves t8571 goal := AffineWireTree.combine t8571 l8571 goal solve8572 solve8573
theorem solve8570 : AffineWireTree.Solves t8570 goal := N8570.conclusion
theorem solve8569 : AffineWireTree.Solves t8569 goal := AffineWireTree.combine t8569 l8569 goal solve8570 solve8571
theorem solve8568 : AffineWireTree.Solves t8568 goal := AffineWireTree.combine t8568 l8568 goal solve8569 solve8576
theorem solve8567 : AffineWireTree.Solves t8567 goal := N8567.conclusion
theorem solve8566 : AffineWireTree.Solves t8566 goal := AffineWireTree.combine t8566 l8566 goal solve8567 solve8568
theorem solve8565 : AffineWireTree.Solves t8565 goal := AffineWireTree.combine t8565 l8565 goal solve8566 solve8577
theorem solve8564 : AffineWireTree.Solves t8564 goal := N8564.conclusion
theorem solve8563 : AffineWireTree.Solves t8563 goal := N8563.conclusion
theorem solve8562 : AffineWireTree.Solves t8562 goal := AffineWireTree.combine t8562 l8562 goal solve8563 solve8564
theorem solve8561 : AffineWireTree.Solves t8561 goal := N8561.conclusion
theorem solve8560 : AffineWireTree.Solves t8560 goal := N8560.conclusion
theorem solve8559 : AffineWireTree.Solves t8559 goal := AffineWireTree.combine t8559 l8559 goal solve8560 solve8561
theorem solve8558 : AffineWireTree.Solves t8558 goal := AffineWireTree.combine t8558 l8558 goal solve8559 solve8562
theorem solve8557 : AffineWireTree.Solves t8557 goal := AffineWireTree.combine t8557 l8557 goal solve8558 solve8565
theorem solve8556 : AffineWireTree.Solves t8556 goal := AffineWireTree.combine t8556 l8556 goal solve8557 solve8584
theorem solve8555 : AffineWireTree.Solves t8555 goal := N8555.conclusion
theorem solve8554 : AffineWireTree.Solves t8554 goal := AffineWireTree.combine t8554 l8554 goal solve8555 solve8556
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

theorem solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1.H3 := by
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
    have v8462 : Valid t8462 x := by
      refine push_valid 38 t8428 ⟨negLinear l8428, true⟩ x v8428 ?_
      change 0 < evalLinear (negLinear l8428) x
      rw [evalLinear_neg, e8428]
      exact neg_pos.mpr (hneg 4792 (by decide))
    have e8462 : evalLinear l8462 x = signedMass w 5767 := eval_mask w 5767 l8462 (by decide +kernel)
    have v8554 : Valid t8554 x := by
      refine push_valid 38 t8462 ⟨negLinear l8462, true⟩ x v8462 ?_
      change 0 < evalLinear (negLinear l8462) x
      rw [evalLinear_neg, e8462]
      exact neg_pos.mpr (hneg 5767 (by decide))
    exact solve8554 x (fun j => hw.nonneg _) (weights_mass w hw) v8554
  obtain ⟨s, h0, hm, he⟩ := hs
  refine ⟨s, h0, hm, ?_⟩
  rw [quadratic_eq_classical] at he
  exact he
end W113Vega13.PhysicalCase

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1.H3 := W113Vega13.PhysicalCase.solution
