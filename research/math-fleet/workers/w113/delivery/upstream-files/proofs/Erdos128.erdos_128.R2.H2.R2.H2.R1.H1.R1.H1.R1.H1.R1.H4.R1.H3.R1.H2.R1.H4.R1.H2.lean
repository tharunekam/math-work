import OMAReductions.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1_H4_R1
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
def t8832 := AffineClosure.negative t0 l0
def l8832 : Linear 13 := ![1,1,-1,1,-1,-1,-1,1,-1,1,1,-1,1]
def t8833 := AffineClosure.positive t8832 l8832
def l8833 : Linear 13 := ![1,-1,-1,1,1,1,-1,1,-1,1,-1,-1,1]
def t8834 := AffineClosure.positive t8833 l8833
def l8834 : Linear 13 := ![1,1,1,-1,-1,-1,1,1,-1,-1,1,1,-1]
def t10430 := AffineClosure.negative t8834 l8834
def l10430 : Linear 13 := ![-1,-1,-1,1,1,1,-1,1,-1,1,-1,-1,1]
def t10580 := AffineClosure.negative t10430 l10430
def l10580 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,-1,1]
def t10656 := AffineClosure.negative t10580 l10580
def l10656 : Linear 13 := ![-1,-1,-1,1,1,1,-1,1,-1,1,-1,1,1]
def t10782 := AffineClosure.negative t10656 l10656
def l10782 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,1,1]
def t10783 := AffineClosure.positive t10782 l10782
def l10783 : Linear 13 := ![1,-1,-1,1,1,1,-1,-1,-1,1,-1,-1,1]
def t10784 := AffineClosure.positive t10783 l10783
def l10784 : Linear 13 := ![-1,-1,1,1,1,1,1,-1,1,-1,-1,-1,1]
def t10785 := AffineClosure.positive t10784 l10784
def l10785 : Linear 13 := ![1,1,-1,-1,1,-1,1,1,-1,1,-1,-1,1]
def t10786 := AffineClosure.positive t10785 l10785
def t10787 := AffineClosure.negative t10785 l10785
def l10787 : Linear 13 := ![-1,1,1,1,1,1,-1,-1,1,-1,-1,-1,1]
def t10788 := AffineClosure.positive t10787 l10787
def l10788 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t10789 := AffineClosure.positive t10788 l10788
def t10790 := AffineClosure.negative t10788 l10788
def t10791 := AffineClosure.negative t10787 l10787
def l10791 : Linear 13 := ![-1,1,1,1,-1,-1,1,-1,1,-1,1,1,-1]
def t10792 := AffineClosure.positive t10791 l10791
def t10793 := AffineClosure.negative t10791 l10791
def t10794 := AffineClosure.negative t10784 l10784
def l10794 : Linear 13 := ![1,1,1,1,-1,-1,1,1,-1,-1,1,1,-1]
def t10795 := AffineClosure.positive t10794 l10794
def t10796 := AffineClosure.negative t10794 l10794
def l10796 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,1,-1,-1,-1,1]
def t10797 := AffineClosure.positive t10796 l10796
def t10798 := AffineClosure.negative t10796 l10796
def l10798 : Linear 13 := ![1,1,1,-1,1,-1,1,1,-1,1,-1,-1,1]
def t10799 := AffineClosure.positive t10798 l10798
def t10800 := AffineClosure.negative t10798 l10798
def t10801 := AffineClosure.negative t10783 l10783
def l10801 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,1]
def t10802 := AffineClosure.positive t10801 l10801
def l10802 : Linear 13 := ![1,1,-1,-1,1,-1,1,1,-1,1,-1,-1,1]
def t10803 := AffineClosure.positive t10802 l10802
def t10804 := AffineClosure.negative t10802 l10802
def l10804 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t10805 := AffineClosure.positive t10804 l10804
def t10806 := AffineClosure.negative t10804 l10804
def t10807 := AffineClosure.negative t10801 l10801
def l10807 : Linear 13 := ![1,1,1,1,-1,-1,1,1,-1,-1,1,1,-1]
def t10808 := AffineClosure.positive t10807 l10807
def t10809 := AffineClosure.negative t10807 l10807
def l10809 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t10810 := AffineClosure.positive t10809 l10809
def t10811 := AffineClosure.negative t10809 l10809
def l10811 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,1,-1,-1,-1,1]
def t10812 := AffineClosure.positive t10811 l10811
def t10813 := AffineClosure.negative t10811 l10811
def l10813 : Linear 13 := ![1,1,-1,-1,1,-1,1,1,-1,1,-1,-1,1]
def t10814 := AffineClosure.positive t10813 l10813
def t10815 := AffineClosure.negative t10813 l10813
def t10816 := AffineClosure.negative t10782 l10782
def l10816 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t10817 := AffineClosure.positive t10816 l10816
def l10817 : Linear 13 := ![1,1,-1,-1,1,-1,1,1,-1,1,-1,-1,1]
def t10818 := AffineClosure.positive t10817 l10817
def t10819 := AffineClosure.negative t10817 l10817
def t10820 := AffineClosure.negative t10816 l10816
def l10820 : Linear 13 := ![1,1,-1,-1,1,-1,1,1,-1,1,-1,-1,1]
def t10821 := AffineClosure.positive t10820 l10820
def t10822 := AffineClosure.negative t10820 l10820
def l10822 : Linear 13 := ![1,-1,-1,-1,1,1,-1,1,-1,1,-1,-1,1]
def t10823 := AffineClosure.positive t10822 l10822
def t10824 := AffineClosure.negative t10822 l10822
def l10824 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t10825 := AffineClosure.positive t10824 l10824
def t10826 := AffineClosure.negative t10824 l10824
def l10826 : Linear 13 := ![1,1,1,1,-1,-1,1,1,-1,-1,1,1,-1]
def t10827 := AffineClosure.positive t10826 l10826
def t10828 := AffineClosure.negative t10826 l10826
def l10828 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,1,-1,-1,-1,1]
def t10829 := AffineClosure.positive t10828 l10828
def t10830 := AffineClosure.negative t10828 l10828
def l10830 : Linear 13 := ![-1,-1,1,1,1,-1,1,-1,1,-1,1,1,1]
def t10831 := AffineClosure.positive t10830 l10830
def t10832 := AffineClosure.negative t10830 l10830
end W113Vega13.C00

namespace W113Vega13.C00.N10786
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10786
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10786.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x3981c,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13202013002]⟩,⟨2,0x1f27c,0x112011000011,[.raw 2 0x35f5ff5 8 0x13002012e020204]⟩,⟨2,0x1e8a6,0x211011000011,[.raw 2 0x3d75ff5 6 0x13002013202]⟩,⟨2,0x4b9ad,0x1001010111002,[.raw 2 0x1f7757f 6 0x12d02012f02]⟩,⟨2,0x1c0b3,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013202]⟩,⟨2,39071,0x110201000111,[.raw 2 0x35fdfd5 8 0x12f02012e020704]⟩,⟨2,39629,0x110211000011,[.raw 2 0x35f5ff5 10 0x130022404012e020204]⟩,⟨2,8502,0x110101000112,[.raw 2 0x35ddfd7 6 0x12f02012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10786.length) := [(2442,0,0),(3772,0,1),(1875,0,2),(1613,0,3),(3874,0,4),(2712,0,5),(3550,0,6),(2854,0,7),(2711,0,8),(3873,0,9),(3049,0,10),(3744,0,11),(2853,0,12),(1898,1,1),(2804,1,2),(2777,1,3),(2778,1,4),(2440,1,5),(3521,1,6),(4448,1,7),(2482,1,8),(3918,1,9),(3356,1,10),(2803,1,11),(3457,1,12),(0x8eb62,1,13),(0x21653,1,14),(0xa1d89,1,32),(0x64806c,1,35),(0x3f837f,1,36),(0x3e129,1,47),(0xd13f9,1,48),(0x6b17a,1,50),(19820,1,53),(1985,2,2),(4016,2,3),(3380,2,4),(4250,2,5),(3599,2,6),(2174,2,7),(4282,2,8),(2811,2,9),(2961,2,10),(3020,2,11),(2679,2,12),(0x74d79,2,48),(2316,3,3),(3672,3,4),(3844,3,5),(3401,3,6),(2450,3,7),(3804,3,8),(2853,3,9),(2923,3,10),(2830,3,11),(3661,3,12),(70578,3,32),(0x15de3a,3,35),(0x80f9e,3,44),(1920,4,4),(2724,4,5),(1642,4,6),(3564,4,7),(2704,4,8),(3381,4,9),(2538,4,10),(3567,4,11),(4803,4,12),(0x2cd32a,4,35),(0x634592,4,36),(43912,4,39),(0x5b5805,4,48),(2072,5,5),(2266,5,6),(3012,5,7),(4106,5,8),(2341,5,9),(3296,5,10),(3585,5,11),(2845,5,12),(1371,6,6),(5750,6,7),(2268,6,8),(3270,6,9),(4119,6,10),(2776,6,11),(3797,6,12),(1469,7,7),(2995,7,8),(4624,7,9),(2928,7,10),(2141,7,11),(2375,7,12),(0x110dd1,7,44),(2061,8,8),(2334,8,9),(3288,8,10),(3579,8,11),(2830,8,12),(2559,9,9),(1950,9,10),(2249,9,11),(4137,9,12),(2544,10,10),(3751,10,11),(2203,10,12),(2139,11,11),(2788,11,12),(2195,12,12),(0x1b670a,12,35),(34948,13,31),(49868,13,33),(0x9350e,13,35),(0x7b00e,14,49),(9322,15,31),(0x1c67a,15,35),(40067,15,49),(0x4e7a6,15,51),(15038,16,26),(0x20e39,16,51),(37047,24,24),(0x46a6f,24,25),(0x1ab00,24,30),(0x5d388,24,34),(0xbb79d,24,36),(11058,24,39),(0x73654,24,44),(0x31bd9,24,46),(0x54e32,24,49),(0x1ed4a,26,44),(0x3df17,26,46),(57694,27,49),(0x2c772,29,49),(99484,29,53),(0x4f74f,31,44),(89302,31,46),(0x19a123,32,36),(6007,32,44),(0xa6c05,32,46),(0x62c77,32,49),(0x9a318,32,51),(0x2c045,32,53),(52698,33,46),(29605,33,53),(0x90e3b,34,34),(10254,35,40),(0x3b5edb,35,44),(0x23180b,35,45),(0x14ea1d,35,50),(0x4884e5,35,52),(0x3ac58,36,36),(0x533824,36,44),(0x51df0,36,46),(0x16c44e,36,49),(0x1956a4,36,50),(64073,44,45),(0x12c0b9,44,53),(0x3ed51,46,50),(0xce167,46,51),(0x2b0914,46,53),(0x2ace86,47,53),(0x40b55,48,48),(0x1e130,49,49),(0x156554,49,50),(0xe6611,49,53),(0x1e25c3,50,50),(0x11eb36,50,53),(0x1a229e,51,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(903,![15,-2,15,-24,-19,27,-17,11,27,27,-40,-8,-37]),(50924,![1,0,-4,4,1,1,-1,2,1,-1,0,0,-2]),(686,![13,-10,17,9,-24,-10,-40,39,-10,-9,7,5,19]),(238,![40,-10,-18,-23,25,-2,-29,-27,-2,-10,-5,34,5]),(2104,![14,8,-10,-24,-28,-1,16,9,-1,-20,40,12,-34]),(1033,![26,25,-28,-24,5,-30,18,28,-30,40,-12,-16,13])]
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
theorem conclusion : AffineWireTree.Solves t10786 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10786

namespace W113Vega13.C00.N10789
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10789
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10789.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0xd9facad56a23371b8c,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13202013002]⟩,⟨2,0x2cea2b2526dcba0bffc,0x1000120111100,[.raw 2 0x1fdf55f 8 0x137022404013002]⟩,⟨2,0x1d9daaa83043d42c726,0x1002100111100,[.raw 2 0x1fdf55f 25 0x5370536053505330531052e021d04180211020e1415013002]⟩,⟨2,0x22d78c77d6563a9ba54,0x1001010111200,[.raw 2 0x1f7757f 6 0x13702012f02]⟩,⟨2,0x1086e498197013a910e,0x110211000111,[.raw 2 0x35f5fd5 8 0x12f020704012e02]⟩,⟨2,0x1975951f51ce2da1438,0x1001010111002,[.raw 2 0x1f7757f 6 0x12d02012f02]⟩,⟨2,0x3a7ff7ff100bf0f498,0x2100100111100,[.raw 2 0x37df55f 6 0x13202012b02]⟩,⟨2,0x2dbd217adc08427d8a4,0x1001011210011,[.raw 2 0x1f75df5 22 0x12a01290128012701261421141a461901af11013502]⟩,⟨2,0x65fc98d9d19bcca2a8,0x110211000011,[.raw 2 0x35f5ff5 27 0x13002240405370536053505330531052e021d04180211020e1415]⟩,⟨2,0x1b41d110a67d5fd133c,0x110101000211,[.raw 2 0x35ddff5 6 0x12f02013702]⟩,⟨2,0x8faccdafc979bfe06c,0x110201000111,[.raw 2 0x35fdfd5 8 0x12f02012e020704]⟩,⟨2,0x711c6bf97ed0c403f0,0x120100111100,[.raw 2 0x37df55f 8 0x135020404012b02]⟩,⟨2,0x18c679e5ac9b40935be,0x120100101100,[.raw 2 0x37df75f 17 0x135020531052c022002190218040d0a0d]⟩,⟨2,0x18c20fe755889a69826,0x110100201100,[.raw 2 0x35dff5f 22 0x13502012a01290128012701261421141a461901af11]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10789.length) := [(0x68532ae8d92a3765d9c,3,13),(0x694ce4fdd6fb34aa56,4,39),(0x833bbb1d5324d9d9d8,13,13),(0x11ef8c6f90bf86fc4a8,13,32),(0x254257e0177bedb7578,13,33),(0x4618863f04d559f29d4,13,44),(0x1f9143e037bc3bb5b2c,13,46),(0x1c63afb90c966088748,13,50),(0x139bea4f5a12bfab9f4,13,51),(0x280b9321dfd386782e,13,54),(0x1e056194799a909415c,14,14),(0x3cc336435dccb9b700e,14,54),(0x111c9ca51b8a04c9f0e,15,44),(0x8121863bd9ba8c30aae,15,51),(0x791a92aa5dd1508755a,15,53),(0x779b7208a5d2e5f794,15,54),(0x13d81eb9d50bf4e12c8,16,31),(0x3c44129eb6b0b5e9e0,16,44),(0x31a7ee009d55e2cd224,16,50),(0x92bb9c165f505ce1caa,16,55),(0x1443d03612791cce044,17,25),(0xc7f0a7c0081c3ebd28,17,29),(0x33766318c0048165ac,17,50),(0x14254ce99400f1f2f1c,19,55),(0x2e28dde5e6dd2559ac0,24,24),(0x2c778f367c8d6660e58,24,34),(0x472db5d0a3f279029bc,24,36),(0xe9563d756885dc44e,24,42),(0x8e62444495526f59bb6,24,46),(0x215ba3cabbc3b86d0ce,24,49),(0x6a7c29a777cf10ab496,24,53),(0x39e8f5d817f17b70e48,25,25),(0xd492a676a7a3b4b9bc,25,26),(0x509df9dcff7dcbf0fd8,25,31),(0x269ba4654fe6054904,25,39),(0x6600d31c076699993ba,25,46),(0x373b0d2375d523e0fb8,25,49),(0xd2de50391ad6999296c,25,51),(0x714272e652a60faae28,26,36),(0x489127da15cf87e220,26,39),(0x417478bf53507f7cda6,26,51),(0xbca3bdbb2c6f7fea02,27,49),(0xda2e10334560bf0d0,29,32),(0x2235ef30b47897bdeca,29,52),(0xb3649ca8088fe55e80,30,31),(0x418a6987e80ce98d7ac,30,36),(0x47d605224a45dfd6524,30,49),(0x28cb3d14a611bfedeec,31,31),(0x639170a1749d0473c7c,31,35),(0x5439a6f60771cc939c,31,44),(0x1b87f1a757a7ce72632,31,49),(0x3007f80ad54b0a589b6,31,53),(0x9567e3b52462394b90,32,32),(0x12e9f730cccfd2a493f2,32,46),(0x1aaabf3f6e7147b4eb6,32,48),(0x1f86102856f348b0020,33,35),(0xea5c4ef4fea82afc308,33,36),(0x20b52a259e6517c3c4,33,39),(0x3e7e26236fabaa979fc,33,50),(0xeba2315a49ba5409318,33,51),(0x76c30d93aa67cf78f5c,33,52),(0xbfe4611c69ac7bf808,35,39),(0x1232bcbd9b0d91b123,38,46),(0x4b44e94e7454085e40,38,53),(0x37e6447b202ec38954,39,48),(0x3d9580871397821fb0,39,50),(0x768f20ad8bf3349155,39,55),(0x2c1b70f48828089e1,40,46),(0xf3c0437f34e5aaa87,40,54),(0x16a1af1e72f270caa2,42,49),(0x500cb9218721693004,42,53),(0x25a97a436688a00733e,44,44),(0x1f5bbc1611b9264e000,44,54),(0x77a7b3e38dba4c7553,44,55),(0x17cdc6976c2a6daa72f,45,51),(0xa7cbd41fa8503d53a5,46,50),(0xd4c2f6b3297efd6a77e,51,55),(0x70fea79d9ad95378d03,52,54)]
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
theorem conclusion : AffineWireTree.Solves t10789 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10789

namespace W113Vega13.C00.N10790
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10790
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10790.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0xd2286f4106,0x112011000011,[.raw 2 0x35f5ff5 8 0x13002012e020204]⟩,⟨2,0x192acd20558,0x1002100111100,[.raw 2 0x1fdf55f 8 0x12e020204013002]⟩,⟨2,0x10bbfbc8a,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13202013002]⟩,⟨2,0xbfd3655e,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013702]⟩,⟨2,0xc06a6dd404,0x1001010111102,[.raw 2 0x1f7755f 8 0x12d020204013702]⟩,⟨2,0x1d787dc4a,0x110101000112,[.raw 2 0x35ddfd7 6 0x12f02012d02]⟩,⟨2,0x680cf62aec,0x1001011210011,[.raw 2 0x1f75df5 22 0x12a01290128012701261421141a461901af11013502]⟩,⟨2,0x27b02ef9a8,0x1021011000011,[.raw 2 0x1f75ff5 8 0x12b020135020404]⟩,⟨2,0xaeff080522,0x1001010111002,[.raw 2 0x1f7757f 6 0x12d02012f02]⟩,⟨2,0xcb2a22d6ea,0x1021011010011,[.raw 2 0x1f75df5 17 0x531052c022002190218040d0a0d013502]⟩,⟨2,0x13d527da6fa,0x110201000011,[.raw 2 0x35fdff5 22 0x13702012a01290128012701261421141a461801af11]⟩,⟨2,0x2bd3e19f38,0x110100201100,[.raw 2 0x35dff5f 22 0x13502012a01290128012701261421141a461901af11]⟩,⟨2,0x8de6f2ca52,0x120100101100,[.raw 2 0x37df75f 17 0x135020531052c022002190218040d0a0d]⟩,⟨2,0x92f65b424c,0x120100111100,[.raw 2 0x37df55f 8 0x135020404012b02]⟩,⟨2,0xcd1f0de7d8,0x110201000111,[.raw 2 0x35fdfd5 8 0x12f02012e020704]⟩,⟨2,0x29daa8e17e,0x110211000111,[.raw 2 0x35f5fd5 8 0x12f020704012e02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10790.length) := [(0x41f81598fe,2,39),(0x916e42a5c5c,2,55),(0x4d92f6f2400,3,4),(0x663778332a0,3,13),(0x12ac126ccc0,3,15),(0xc129c1394c,3,33),(0x747cd70d638,3,51),(0xc26d3596a4a,3,52),(0x675f1c2cf1e,3,54),(0x1e1e68d33c0,4,18),(0xc04d40264,4,39),(0x96ec0703392,4,51),(0x10b579294138,4,55),(0xef6fed2e6d8,7,44),(0x1a3b75c0e34,7,45),(0x26833300a456,7,53),(0x187c072c0b0,13,13),(0xfb66c602c,13,44),(0x1be9e361d26,13,48),(0xfb66c602c,13,50),(0x33e4c546f86,13,51),(0xcc9272e4e8,14,14),(0x3684510d758,14,54),(0x53b551c2fc,15,31),(0x1f93761094,15,35),(0x10fcd68f028,16,35),(0xa3821cdffc,17,25),(0x1f863123134,24,24),(0x245e6036a0,24,36),(0x35b943144,24,39),(0x1f4b0682f30,24,52),(0x843f92b44c,25,25),(0xb6d4821f7c,25,29),(0x8534a25964,25,32),(0xdf7885ee0,25,33),(0x33722699342,25,46),(0x5e2ef46df02,25,48),(0x198c5482ff6,25,49),(0x129c75fa14,26,31),(0x8076ca90f08,26,35),(0x20bcd6dde10,26,36),(0x1cf8d71229a,26,44),(0x1cf8d71229a,26,50),(0x512bd1771d4,26,52),(0x3fb8a0f2d8,29,48),(0x651d07a6c14,31,35),(0x10a68052ed6,31,44),(0xe3747c82c6,31,49),(0x53f178cfa4,31,54),(0xc0c44997c8,32,32),(0xa650bc35c,32,38),(0x58def73f9e2,32,46),(0x213814ea0c,32,48),(0x142e4ec840c,32,52),(0x1eddc81b19c,33,50),(0x933999cfe2,33,52),(0x4f70db47a4a,33,55),(0x5de2867d200,35,35),(0x1d5a5d8514a,35,51),(0xa27a87c50a4,35,53),(0x13e9b24be38,46,52),(0x2cff6105504,48,49),(0x2cff6105504,48,50),(0x23dbb5aaaa5,51,52),(0x23dbb5aaaa5,52,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 66
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t10790 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10790

namespace W113Vega13.C00.N10792
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10792
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10792.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 22 → CachedRows.Data := ![⟨2,0x77f87cf5840d7aa33786,0x112011000011,[.raw 2 0x35f5ff5 23 0x130020537053305320531052e0a23021d0618020e0f13]⟩,⟨2,0x8392c9f099e76203bc36,0x110102001110,[.raw 2 0x35dff57 27 0x13702193605340a330a320a310220101904180217040f020e2817]⟩,⟨2,0x213e2da9edc2122ec95a,0x1002100111100,[.raw 2 0x1fdf55f 23 0x537053305320531052e0a23021d0618020e0f13013002]⟩,⟨2,0xd254504b1a48f3c1be98,0x110100201100,[.raw 2 0x35dff5f 22 0x13502012a01290128012701261421141a461901af11]⟩,⟨2,0x34b17b43ba468deaf726,0x1001010112001,[.raw 2 0x1f775fd 6 0x12d02013702]⟩,⟨2,0x6177dcdb11ffee62656,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13202013002]⟩,⟨2,0x3602c2638ac0d7a40430,0x1001012110001,[.raw 2 0x1f775fd 27 0x193605340a330a320a310220101904180217040f020e2817013702]⟩,⟨2,0x48d504e164f05f59bfba,0x120100101100,[.raw 2 0x37df75f 17 0x135020531052c022002190218040d0a0d]⟩,⟨2,0x8748924d9a6818ca63c,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013202]⟩,⟨2,0x1305c7ae5a41020f1d3e,0x110201000101,[.raw 2 0x35fdfdd 14 0x1360132013106012e0207020106]⟩,⟨2,0x80f3c8eccfd57c14e5a,0x110201000111,[.raw 2 0x35fdfd5 8 0x12f02012e020704]⟩,⟨2,0x38eb870c21a1421b592e,0x110101000102,[.raw 2 0x35ddfdf 12 0x1360132013106012d020104]⟩,⟨2,0x24e8959065015040fb48,0x110211000011,[.raw 2 0x35f5ff5 25 0x1300224040537053305320531052e0a23021d0618020e0f13]⟩,⟨2,0x7435c548f9e63d004ae4,0x1001210111000,[.raw 2 0x1f7757f 8 0x12e020704012f02]⟩,⟨2,0x60e95507b5587ed16e0,0x11201000011,[.raw 2 0x3d7dff5 12 0x1310130012e060132020704]⟩,⟨2,0x6e3e33a6a63932abb92,0x1001011210011,[.raw 2 0x1f75df5 22 0x12a01290128012701261421141a461901af11013502]⟩,⟨2,0x559628d17f50bdadd0e,0x1001210111010,[.raw 2 0x1f77577 14 0x12e020702010601360132013106]⟩,⟨2,0x97c455e4e33badb1662,0x120100111100,[.raw 2 0x37df55f 8 0x135020404012b02]⟩,⟨2,0x14aa53ee1b00e94be6c2,0x11011200011,[.raw 2 0x3d75ff5 19 0xa3505310a30052c0220061902180a0f013202]⟩,⟨2,0x229c6223c271c77437e6,0x1021011000011,[.raw 2 0x1f75ff5 8 0x12b020135020404]⟩,⟨2,0xe4dc54766c8aa223304,0x1001001210011,[.raw 2 0x1f7ddf5 25 0x537053305320531052e0a23021d0619020e0f130135020704]⟩,⟨2,0x6012f418e05f88495d2,0x1001000111102,[.raw 2 0x1f7f55f 10 0x1330202040130022404]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10792.length) := [(0x165e2a33a984606b3306,4,41),(0x44bde937b2c174a907c,4,42),(0x138cbe64acc1fae2ea74,13,33),(0x1b53bd66f1507f92be3de,13,44),(0xd3d4f05443f545287b40,13,50),(0xc09b015c39faf89b1d92,13,55),(0x1a946f4d77b8599d0c48,14,26),(0x72cbcc8054a4c4188bcc,14,29),(0x53bdb4e3be2784a4a1c8,14,50),(0x199d2e212575404cf0be,14,55),(0xa934a9dd62401a76ecc,15,15),(0x1abb00a9786b13fedd20,15,16),(0x2beabcd60abb4c955054,15,31),(0x384e7113353a67e129cc,15,36),(0x9e8aee082778cc35df40,15,44),(0x1524680a97f4414455510,15,53),(0x34df8c6846ff4027c164,16,26),(0x114343d4dfd2acad41dd8,16,35),(0x1e4dfab72171096d281a,16,54),(0x77eb7bbee2cff8cfd854,17,50),(0x2731e262491b3c358c28,20,24),(0x1609af6355b64e807c6c,21,24),(0x37624a64f72c184c747e,22,54),(0x6923aa46875086cec620,23,51),(0x71f736a57c4b904fa98c,24,24),(0x7fffcb810d1392446a8,24,40),(0x25c638fde665310c058,24,41),(0xb22f520f4d62008a11a,24,42),(0xa549755bc64adc0fceba,24,46),(0x2b93d185f0d2c28e30c2,24,49),(0xe3037a0b78dc8c45c650,25,25),(0x27e8de52945e297d608c6,25,46),(0x1167669c70a48c505b794,25,49),(0x1fed21ee740646ea2a8,26,39),(0x309285cde290073688a6,26,44),(0x43ac02de544ad06146b8,27,49),(0xedca5cd9e65cd46cf00,29,29),(0x9017c9f6c1d3bf5d73bc,29,32),(0x15f30fc21e8dfbb5eed8,29,33),(0x8769c891c37fa5c7906e,29,50),(0x43e38fa1d83ae6139262,29,54),(0x3804c4b6f07c46de0614,30,35),(0x8da9313712eb2f5ec6d6,30,49),(0x11bb1adabb760ac3b16d6,31,44),(0x5ac49cc0bc7ac648994e,31,49),(0x358994f0a42371d0463e,31,51),(0xa084cbcd2d8a9d02567a,31,53),(0x66539b22db842d5592e,32,46),(0x77662526bea74bb25f22,32,53),(0x1bbecb2e3a6bcd4ead12a,32,55),(0x1ead5924ed806ef217c0,33,33),(0x11920dad350237d1c1612,33,49),(0x114e221fcd1ce02409756,33,50),(0x11cd44bc4cb33898aa6bc,33,51),(0x63164e1cbd75100632,35,39),(0xa3a0e0e49749012891a,36,38),(0x2aae8af42d49471eee14,36,40),(0xf0172dd9542dd9682d5,38,44),(0x797fe64fdf3be741feb,38,50),(0x14a0bf2ae199a12cd213,38,51),(0x17e26a2c1e7a2115771,38,55),(0xcb25156d6967b43ae14,39,55),(0x514b71fc0e73b22bb6c,40,51),(0xd4585877490a493e5d2,40,54),(0xa06428c63fd9da28bee,41,49),(0x2e928dde04c601fe9059,41,54),(0x583def11eda1d06e2782,44,45),(0x7f7351fb57bbe93fa65a,44,54),(0x1738c311477f10bea3700,46,52),(0x4035160fbb24c98b4595,49,49)]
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
theorem conclusion : AffineWireTree.Solves t10792 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10792

namespace W113Vega13.C00.N10793
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10793
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10793.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0xb86499d8eb,0x112011000011,[.raw 2 0x35f5ff5 8 0x13002012e020204]⟩,⟨2,0xfe190ff258,0x1002100111100,[.raw 2 0x1fdf55f 8 0x12e020204013002]⟩,⟨2,0x658147a409,0x1001010110002,[.raw 2 0x1f775ff 8 0x13702012f020304]⟩,⟨2,0x69d5534264,0x1001010210011,[.raw 2 0x1f77df5 12 0x13702010401350134013006]⟩,⟨2,0x83ba3a9a05,0x1001011210011,[.raw 2 0x1f75df5 22 0x12a01290128012701261421141a461901af11013502]⟩,⟨2,0x9f40374696,0x1001210111000,[.raw 2 0x1f7757f 8 0x12e020704012f02]⟩,⟨2,0xdad88e17bb,0x110101001112,[.raw 2 0x35ddf57 8 0x12f020304013702]⟩,⟨2,0x20ac5af906,0x1021011010011,[.raw 2 0x1f75df5 17 0x531052c022002190218040d0a0d013502]⟩,⟨2,0x2c984bfba2,0x110101001102,[.raw 2 0x35ddf5f 14 0x136013201310203080137020104]⟩,⟨2,0x689da6950,0x120100111100,[.raw 2 0x37df55f 8 0x135020404012b02]⟩,⟨2,0xb48ddc62cc,0x120100101100,[.raw 2 0x37df75f 17 0x135020531052c022002190218040d0a0d]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10793.length) := [(0x7964abe0176,1,14),(0xc6ddce80c0,1,17),(0x6a72594ea71,3,44),(0x1e67a1d44f,3,46),(0x8c7b82f25e6,3,49),(0x1183c15f687d,3,50),(0x38cf83bd4d,4,39),(0x1719cddee15,4,46),(0x4011390e3fa,4,51),(0x70624aa2adb,4,54),(0x171145546b0,7,36),(0xb1fb1dfddb1,7,44),(0x121a49d46505,7,53),(0x978db09432,13,13),(0x41f3b036c8,13,33),(0x1f330d144e2,13,44),(0xea3f4527,13,49),(0x11ef338cd2d,13,50),(0x2ada995b15f,13,51),(0x587b212b1c,13,52),(0x11d7bc94f5c,13,54),(0x2922285a2c,14,14),(0x6a93ebde6e,14,50),(0x4927e1a517,14,52),(0x2f4d006b18,16,35),(0xb1c48a7aba,24,24),(0x2c1dd6dab6,24,25),(0x52c865c424,24,26),(0x877fa2cf32,24,31),(0x31cb303f67e,24,36),(0x35e092eed4,24,39),(0x351c279c36,24,46),(0x234603c926d,24,49),(0xa25939eb98,24,50),(0x52b47d91d28,24,51),(0x1077475340a,25,25),(0xfd11869f82,25,29),(0x136e5e39bae,25,46),(0x843a60bef4,25,48),(0x17a680358c,25,54),(0xe5cc833648,26,36),(0x5e3c9e8190,26,44),(0xb576bb3867,26,46),(0x16766ecc83f,26,49),(0x28282b633c8,26,50),(0x8140176fc6,29,32),(0x79d1854ac,29,33),(0x21743a5bf2,29,52),(0x4bc8670ad4,29,54),(0x54a8595dc4,30,36),(0x636ee74060,30,49),(0xfcfe20697a,31,44),(0x4f3c9b9c5a,31,46),(0x574ae27bc,32,33),(0x14743e146c4,32,36),(0x146db245f8,32,39),(0x2de7ed949d7,32,46),(0x197dda17c11,32,49),(0x2b82bb3a66a,32,50),(0x12743776bc,32,53),(0x2165ce90ac4,32,54),(0xbd336e3c52,33,33),(0x42ac68c2d,33,39),(0x28074f6887a,33,46),(0x25c22711148,33,49),(0x1c7198ed3ed,33,50),(0x11297aed765,33,52),(0x682d63b065,33,54),(0xf6d2bd5b950,35,35),(0x7dddfe6442e,35,36),(0x5c53f71ea03,35,44),(0xd3a4df6a6a,36,54),(0x2b5dee0b5,39,52),(0x3b204085de,46,54),(0x10137c58cbf,51,52)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 66
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t10793 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10793

namespace W113Vega13.C00.N10795
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10795
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10795.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,25871,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013202]⟩,⟨2,53978,0x110211000111,[.raw 2 0x35f5fd5 8 0x12f020704012e02]⟩,⟨2,52086,0x112011000111,[.raw 2 0x35f5fd5 8 0x130020204012e02]⟩,⟨2,0x24dd7,0x112011000011,[.raw 2 0x35f5ff5 8 0x13002012e020204]⟩,⟨2,0x32325,0x1021011000011,[.raw 2 0x1f75ff5 19 0x12b020a3405320531052e0620021a020f0f0f]⟩,⟨2,60320,0x1002100111100,[.raw 2 0x1fdf55f 8 0x12e020204013002]⟩,⟨2,0x1c973,0x2100100111100,[.raw 2 0x37df55f 6 0x13202012b02]⟩,⟨2,50509,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13202013002]⟩,⟨2,0x292ef,0x1001010111002,[.raw 2 0x1f7757f 6 0x12d02012f02]⟩,⟨2,0x1c096,0x110101000112,[.raw 2 0x35ddfd7 6 0x12f02012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10795.length) := [(20406,0,0),(40350,0,1),(41029,0,2),(41012,0,3),(40548,0,4),(40778,0,5),(40562,0,6),(41050,0,7),(40799,0,8),(41019,0,9),(40510,0,10),(40762,0,11),(40851,0,12),(20590,1,1),(40767,1,2),(39757,1,3),(40807,1,4),(41613,1,5),(0x6e116,1,6),(40178,1,7),(40772,1,8),(40341,1,9),(41448,1,10),(40628,1,11),(0x10b67d,1,12),(0xddaa9,1,14),(0x3bd12,1,24),(47679,1,38),(0x158ac5,1,50),(0x1500df,1,51),(0x2a250e,1,53),(21027,2,2),(40268,2,3),(40242,2,4),(40367,2,5),(40291,2,6),(41130,2,7),(41038,2,8),(41400,2,9),(39829,2,10),(40869,2,11),(41043,2,12),(21025,3,3),(40555,3,4),(40810,3,5),(39880,3,6),(41673,3,7),(40366,3,8),(40793,3,9),(40777,3,10),(40717,3,11),(41532,3,12),(20468,4,4),(41422,4,5),(41444,4,6),(40289,4,7),(40571,4,8),(40330,4,9),(41505,4,10),(40549,4,11),(40374,4,12),(0xa8be6,4,35),(0x29444a,4,36),(63155,4,39),(0x206ba,4,46),(20131,5,5),(41435,5,6),(40114,5,7),(41072,5,8),(40699,5,9),(41129,5,10),(40637,5,11),(40911,5,12),(20692,6,6),(40027,6,7),(40694,6,8),(40195,6,9),(41202,6,10),(41656,6,11),(40108,6,12),(20771,7,7),(40841,7,8),(41197,7,9),(40461,7,10),(40237,7,11),(41733,7,12),(0x27fc77,7,49),(0x23d0ac,7,52),(20327,8,8),(40719,8,9),(40745,8,10),(40921,8,11),(40711,8,12),(20514,9,9),(40258,9,10),(40918,9,11),(41179,9,12),(20739,10,10),(41104,10,11),(40346,10,12),(39826,10,25),(20022,11,11),(40508,11,12),(20329,12,12),(0x1a1f7,12,53),(0x4427e,13,25),(0x814e4,13,49),(0x4b378,13,50),(0x31e16,13,51),(0xc81e0,13,52),(0xe6e00,13,53),(31649,14,25),(37428,14,52),(57484,15,25),(0x1e983,15,36),(0x41d7c,15,52),(0x1c1d89,24,35),(0xc7731,24,36),(6034,24,39),(0x8d64f,24,44),(28242,24,46),(0x22d88,25,32),(0x16cd1f,25,35),(0x72f91,25,43),(0x186b4,25,44),(0x1fa4c6,25,46),(0x7de94,25,49),(0x555df,25,50),(0x40229,25,51),(0x6f8b2,25,52),(0x196a4a,26,36),(9792,30,44),(405,30,49),(0x1ba88,30,51),(0x8fcfb,31,36),(0x1cf67,32,32),(38715,32,33),(0x1fb777,32,36),(0x3f55b,32,46),(0x49af3,32,51),(0x68a76,32,52),(0x193c02,35,52),(0x6ced3a,35,53),(0x149862,36,36),(27885,36,45),(0x74d42,36,49),(0x145f54,36,50),(0x2f2d6d,36,52),(0x98599,36,53),(18044,39,49),(0x40f98,44,53),(0x47b0c,45,52),(0x18f322,46,53),(0xe6f5f,48,49),(0x7da59,49,49),(72889,49,52),(0xde2d1,49,53),(59301,50,50),(0x2ea3f,50,53),(0x2eff5,52,52),(0x72637,52,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(666,![10,4,40,-26,-7,-17,8,-14,14,25,-38,15,-10]),(29173,![3,-3,-4,1,3,-4,4,-4,-1,1,0,4,3]),(864,![14,-30,11,37,-18,-23,-38,32,-3,17,-22,-5,40]),(17185,![0,2,0,0,3,-1,1,0,2,2,-2,2,-4]),(976,![3,-18,-4,5,-25,9,-12,4,-19,-19,24,-17,40]),(1867,![5,-11,-40,25,20,2,17,-19,-8,-8,12,14,-2]),(0x26323,![0,1,0,-4,-1,-1,2,-3,0,0,1,2,1]),(121,![13,19,0,17,12,-39,-14,-2,9,9,-15,12,40]),(41,![0,3,-6,-9,7,22,-30,16,-12,-12,-9,40,1])]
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
theorem conclusion : AffineWireTree.Solves t10795 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10795

namespace W113Vega13.C00.N10797
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10797
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10797.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x458794cdaa8,0x1001010111002,[.raw 2 0x1f7757f 6 0x12d02012f02]⟩,⟨2,0xd0a20bc750,0x1001210111000,[.raw 2 0x1f7757f 10 0x1360130012e06012f02]⟩,⟨2,0x57790db968,0x1002100111100,[.raw 2 0x1fdf55f 8 0x12e020204013002]⟩,⟨2,0x7e995686b0,0x112011000011,[.raw 2 0x35f5ff5 8 0x13002012e020204]⟩,⟨2,0x450049a3208,0x1000120111100,[.raw 2 0x1fdf55f 6 0x13602013002]⟩,⟨2,0x104094b0088,0x110211000111,[.raw 2 0x35f5fd5 23 0x5360534052f0a240220021f021b0219020e0f13012e02]⟩,⟨2,0xf3c496fbf0,0x110211001111,[.raw 2 0x35f5f55 22 0x12a01290128012701261421461f141a01af11013502]⟩,⟨2,0xeb10c0a4f8,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13202013002]⟩,⟨2,0x3768773e758,0x1021011000011,[.raw 2 0x1f75ff5 27 0x12b0205350f3405330532053102210a20021a02180210020f1917]⟩,⟨2,0x1e39289518,0x110101000112,[.raw 2 0x35ddfd7 6 0x12f02012d02]⟩,⟨2,0x1c3b6bd9bd0,0x110201001111,[.raw 2 0x35fdf55 12 0x12f02030401360135013006]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10797.length) := [(0x221aea77520,1,13),(0xd9104e07570,1,14),(0x448c1d87990,1,32),(0x11096396efb0,1,33),(0x22e9d54c3b0,3,32),(0x226897cb5f58,3,44),(0x201682d97a20,3,45),(0x8e0a3291ee0,13,35),(0x7c6d66b3f38,13,44),(0xb9b1957f20,13,49),(0xb4793ed5d38,13,50),(0x77bbe4c0630,13,51),(0x3387d543e0,13,53),(0xdadbc32ce0,14,14),(0x3df8c7b1c8,14,39),(0x6e1b7f57978,14,49),(0x1b8fea1d7a0,14,53),(0x255d4ba6a72,15,52),(0x2b783c07190,16,54),(0x84e413e0c0,21,25),(0x2c37bf77a88,21,52),(0x163294bb580,22,25),(0x42dcff811b8,22,52),(0x1b06c097de2,23,52),(0x2351f9166c0,24,31),(0xa9baf753b90,24,36),(0x653dbcad98,24,39),(0x65861104f90,24,49),(0x15e55a17c00,24,51),(0x4d14c7ecc38,24,52),(0xfaa4ac35b28,24,53),(0x39f6e554770,24,54),(0x34a9db5a370,25,29),(0x3030c999f0,25,32),(0x4efbfb45e0,25,39),(0x247e669270,25,41),(0x15b516bb888,25,44),(0x3b0f225d018,25,46),(0x4dcf123a3e8,25,49),(0x7b69b89d2e0,25,51),(0x133a6ce8cd8,25,53),(0xb1e91b1c410,26,35),(0x2c345367a8,26,39),(0x91f6cfcee70,26,50),(0x244ea1c8c80,26,54),(0xdeb149f440,30,32),(0x129633de72f0,30,35),(0x1d9a5dde930,30,52),(0xe5a9c734308,30,54),(0x3ce1ba60a8,31,44),(0x116be61db10,31,49),(0xc94b34f3e00,31,52),(0x3a7a38b62f0,31,54),(0x10b8ac1b240,32,32),(0x29af095fdc0,32,33),(0x10eafee8c2f0,32,36),(0x134070cac830,32,46),(0x1dcf70165a0,32,49),(0x2cca4122960,32,52),(0x9b590b55410,33,35),(0x19f3f6df3910,33,36),(0x504c0f413d8,33,49),(0x4bb03e68e40,33,53),(0x94d909b938,35,38),(0x131e31fcbb8,35,40),(0xb34892548d8,35,44),(0x6175d715d48,35,45),(0x41f620abb,40,52),(0x19703a80ac,42,52),(0x11359b1983cc,44,54),(0xa1bbc24f388,49,52),(0xa415ee24e5c,49,54),(0x2aad5081437c,51,54),(0x4f058d36033,52,54),(0xf7674ac5c84,54,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 66
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t10797 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10797

namespace W113Vega13.C00.N10799
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10799
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10799.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x4100c15e630d0,0x112011000011,[.raw 2 0x35f5ff5 23 0x130020536053505320531052c0220021a041802110f13]⟩,⟨2,0x1119f59572760,0x1002110111100,[.raw 2 0x1fd755f 22 0x12a01290128012701261421141a461801af11013602]⟩,⟨2,0x21e9d78bb6044,0x1002100111100,[.raw 2 0x1fdf55f 23 0x536053505320531052c0220021a041802110f13013002]⟩,⟨2,0x843f90f332350,0x1001010111002,[.raw 2 0x1f7757f 6 0x12d02012f02]⟩,⟨2,0x587b5088d5788,0x1021011000011,[.raw 2 0x1f75ff5 27 0x12b0205350f3405330532053102210a20021a02180210020f1917]⟩,⟨2,0x4f7f284a863d0,0x120100111100,[.raw 2 0x37df55f 27 0x5350f3405330532053102210a20021a02180210020f1917012b02]⟩,⟨2,0x26c4d23968c0c,0x2100100111100,[.raw 2 0x37df55f 6 0x13202012b02]⟩,⟨2,0x5757d02c86994,0x110201000111,[.raw 2 0x35fdfd5 8 0x12f02012e020704]⟩,⟨2,0x2d929efac2f0,0x110201001111,[.raw 2 0x35fdf55 23 0x536193305320531142f01270a210c1f37110135020704]⟩,⟨2,0x28564f8e440a0,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13202013002]⟩,⟨2,0x9ac62f8e3344,0x1001000211001,[.raw 2 0x1f7fd7d 25 0x1330205350a34053205310a240420061e04190218040e0f15]⟩,⟨2,0x357e74e0e01b4,0x110201000011,[.raw 2 0x35fdff5 24 0x136022404012a01290128012701261421141a461801af11]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10799.length) := [(0x106c0b9b7852f8,1,31),(0x200027867f9630,1,50),(0x1b51837cba8198,1,54),(0x4188c1bb171438,3,3),(0x1adb21f4f08730,3,13),(0x1e1996aac7b078,3,32),(0x28e85e0034ba10,3,44),(0x60bbddb8e00a8,3,51),(0x12e1f5ea8ee4a8,4,31),(0x1948cc14b11e48,7,44),(0x4e97506863318,13,25),(0x534d093277a84,13,44),(0xbb86a343ebd4c,13,50),(0x2c0d4db13ba46,13,52),(0x8aa9ea5eaf528,13,54),(0x4b5d2cabf48dc,14,55),(0x1313ce81709560,15,35),(0xad099c0217214,16,55),(0x26597238ef04,17,53),(0x8824f0d450060,20,36),(0xb5a9939f7408,22,35),(0xd8ff86ec3b7c0,24,24),(0x27b1734ff2558,24,25),(0x20b22fe220ec0,24,31),(0xbe90ccd67e408,24,35),(0x1e72ffedab3a0,24,36),(0x823d5d74da28,24,39),(0x8faff707dc9cc,24,50),(0x9663e55b9060,25,25),(0x68c5dedba8960,25,26),(0xf603b538d730,25,29),(0xf077928169998,25,32),(0x7b900c27bea30,25,33),(0x58c5cce188b40,25,45),(0x22bb35addef3d0,25,46),(0x8205ce56284f4,25,51),(0x3da0879426ee,25,52),(0x1024f351de7be0,26,35),(0x1c2db91a45d130,26,36),(0x564f45be7b508,26,50),(0x125bc3d255c400,29,36),(0x12a12b32bf1e2a,29,52),(0xc7f61c3bce70,29,54),(0x26b18be38cd10,30,32),(0x21653142842110,30,35),(0x7414a3aaa6730,30,49),(0x60bbddb8e00a8,30,52),(0x1ff20caf2d578,30,53),(0x1c8b514cd68b8,31,32),(0x398e202a27e04,31,44),(0x155dec96cf512,31,52),(0x7e4b755007fd8,32,32),(0x84e6cbc990c38,32,33),(0x6a3a5f08d0f50,32,36),(0x308f11b78e0a0c,32,46),(0x1e930b7664d01a,32,52),(0x60768c2130c94,32,54),(0x439932a13610,33,33),(0x1da7d8b4b2e718,33,36),(0x1a04b78bca5894,33,50),(0x2f533f68354ac4,35,44),(0x33a78b5db61fc,36,38),(0x17f0d1d0707fba,36,52),(0x318719752f2,39,39),(0x15e2cadb49e0,39,50),(0x32bf5efd6484,39,53),(0xfdf828baa332,39,55),(0x14c6e2283ee7b2,44,44),(0xc114da77abfb8,44,50),(0x322817aef310e,44,55),(0xb8326ddc97ca4,47,52),(0xa3a17800d2e84,49,49),(0x1a59f52e13de9e,49,55),(0xb5a183c088018,50,50),(0x2899174f6e2ee,51,55),(0x65340ac7a0189,52,52),(0x3a5fa852cb8b,52,54),(0x199cbfde26710a,53,54),(0x1491607fcf918c,53,55),(0x7255626b801b10,54,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 75
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t10799 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10799

namespace W113Vega13.C00.N10800
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10800
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10800.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x8b85d992,0x110201000111,[.raw 2 0x35fdfd5 17 0x12f020537052e021f02190418020d0a0d]⟩,⟨2,0x1bf75f817,0x1002110111100,[.raw 2 0x1fd755f 22 0x12a01290128012701261421141a461801af11013602]⟩,⟨2,0x3680459,0x110201001111,[.raw 2 0x35fdf55 23 0x536193305320531142f01270a210c1f37110135020704]⟩,⟨2,0x128a76cef,0x110211001111,[.raw 2 0x35f5f55 22 0x12a01290128012701261421461f141a01af11013502]⟩,⟨2,0x417195f3,0x1001210111100,[.raw 2 0x1f7755f 24 0x12a01290128012701261421141a461801af110136022404]⟩,⟨2,0x2a4dd7d17,0x1002100111100,[.raw 2 0x1fdf55f 23 0x536053505320531052c0220021a041802110f13013002]⟩,⟨2,0x3da42b4b2,0x1021011000011,[.raw 2 0x1f75ff5 27 0x12b0205370a3514340a32053104210e20041a02180216040f2817]⟩,⟨2,0x27c5e6ce8,0x120100111100,[.raw 2 0x37df55f 27 0x5370a3514340a32053104210e20041a02180216040f2817012b02]⟩,⟨2,0x5b4e0a51a,0x110201000011,[.raw 2 0x35fdff5 24 0x136022404012a01290128012701261421141a461801af11]⟩,⟨2,0x2ea17006,0x1001210110100,[.raw 2 0x1f775df 27 0x5350a34053205310a24042004190818040e0f1301360224020306]⟩,⟨2,0x1e1980dcc,0x1001210110000,[.raw 2 0x1f775ff 23 0x1350207040536193305320531142f01270a210c1f3711]⟩,⟨2,0x3bcdb0906,0x1001010210011,[.raw 2 0x1f77df5 48 0x5a350196341e331e321e3101293c240c213a1a60190c10180f02c5190a3705310a230220021f02180211020e0a060f13]⟩,⟨2,0xb4319e6c,0x1001011210011,[.raw 2 0x1f75df5 24 0x12a01290128012701261421141a461901af110137020204]⟩,⟨2,0x2bffccb4d,0x110101201100,[.raw 2 0x35ddf5f 48 0xa3705310a230220021f02180211020e0a060f135a350196341e331e321e3101293c240c213a1a60190c10180f02c519]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10800.length) := [(0x4b492564,3,24),(0x21e00337a,3,26),(0xa41359067,3,44),(0xcb261e315,3,49),(0x17c3cbe8de,4,31),(0x441ca80ad8,4,51),(0x37853d6aa,6,13),(0x6c7fce9dc,6,17),(0x686d6f2e,6,33),(0x14f68e499,6,38),(0x1c5f6c9d7,7,49),(0x23bd1c562a,7,55),(0x641df597a,12,13),(0xe1bf654e,13,13),(0x2da9ec73,13,38),(0x5ca3e1faa,13,50),(0x895ea7642,13,51),(0x95fc16476,13,54),(0x45ceba36a,13,55),(0x2080fa974,14,14),(0x5d42e00c,14,16),(0x311e7b5a8,14,30),(0x4971e4a4c,14,44),(0x2514ed9de,15,31),(0xc711a112,17,32),(0x2683be84e,24,24),(0x16e770870,24,35),(0x9a847310,24,38),(0x37b2f780,24,39),(0x7493980f,24,50),(0x5707a2b80,24,51),(0x3513af06c,25,25),(0x9e7027e2,25,26),(0x3ea512b9a,25,31),(0x4499ffb30,25,33),(0x41467360e,25,49),(0xb068c120,25,50),(0x4cf5003e7,25,52),(0xa84b3bada,25,53),(0x12a95e5ccf,25,54),(0x35ac9b1f9,25,55),(0x169b251c8,26,31),(0x121ec7b4f8,26,35),(0x1c4716043c,26,36),(0x3c3a3adec,26,44),(0x9194e3587,26,50),(0x2bae95464,31,32),(0x7de8e71ec,31,35),(0x5707a2b80,31,49),(0x5cb4520ab,31,52),(0x65235ef2d,31,55),(0x6b724fd3e,32,32),(0xe927301e,32,36),(0xcd9f2551d,32,53),(0xcaef0b9d6,32,55),(0x1babe9ebe,33,33),(0x18ce9e5ade,33,36),(0x5e50dc38f,33,50),(0x11d7c958ef,33,54),(0x22a4f66b4,33,55),(0x3b8bd328b,35,44)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 60
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t10800 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10800

namespace W113Vega13.C00.N10803
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10803
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10803.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x104e63ed,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13202013002]⟩,⟨2,0x5e7fa83,0x112011000011,[.raw 2 0x35f5ff5 8 0x13002012e020204]⟩,⟨2,0x2eab941,0x211011000011,[.raw 2 0x3d75ff5 6 0x13002013202]⟩,⟨2,0x1045229f,0x1001010111002,[.raw 2 0x1f7757f 6 0x12d02012f02]⟩,⟨2,0x677f002,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013202]⟩,⟨2,0xa5ae0c,0x2100100111100,[.raw 2 0x37df55f 6 0x13202012b02]⟩,⟨2,0x2016968,0x110201000111,[.raw 2 0x35fdfd5 8 0x12f02012e020704]⟩,⟨2,0x915883a,0x110101000112,[.raw 2 0x35ddfd7 6 0x12f02012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10803.length) := [(0xa4188,0,0),(0x14828e,0,1),(0x148265,0,2),(0x1482db,0,3),(0x148275,0,4),(0x148311,0,5),(0x148265,0,6),(0x148380,0,7),(0x1482e7,0,8),(0x148293,0,9),(0x148215,0,10),(0x14824a,0,11),(0x1481f3,0,12),(0x19e69b87,0,51),(0xa416d,1,1),(0x148367,1,2),(0x14822c,1,3),(0x14826e,1,4),(0x14829e,1,5),(0x148245,1,6),(0x14824c,1,7),(0x148280,1,8),(0x148327,1,9),(0x14827d,1,10),(0x1482ca,1,11),(0x148317,1,12),(0x283af9f,1,14),(0x123cd9f0,1,32),(0xa42a3,2,2),(0x1480c5,2,3),(0x1481f0,2,4),(0x148262,2,5),(0x14813e,2,6),(0x14811a,2,7),(0x1482a5,2,8),(0x14845f,2,9),(0x148224,2,10),(0x14835f,2,11),(0x1483bd,2,12),(0x5989ddec,2,36),(0xa4204,3,3),(0x14833a,3,4),(0x1482b5,3,5),(0x1483b8,3,6),(0x1483b2,3,7),(0x1482be,3,8),(0x14814b,3,9),(0x148328,3,10),(0x148245,3,11),(0x1481c3,3,12),(0x1c7181a3,3,13),(0x1b2ed018,3,32),(0x13028a2ac,3,35),(0x487596bc,3,44),(0xa418e,4,4),(0x148281,4,5),(0x14834e,4,6),(0x14829b,4,7),(0x148278,4,8),(0x14820f,4,9),(0x14833a,4,10),(0x15c9e94e9,4,11),(0x1482ba,4,12),(0x5314a382,4,35),(0xe17ceae1,4,36),(0x2e18999d,4,44),(0x6c05798,4,47),(0xa997f663,4,48),(0x354a17d,4,52),(0xa416d,5,5),(0x14828f,5,6),(0x148342,5,7),(0x1482ef,5,8),(0x148295,5,9),(0x148255,5,10),(0x14827e,5,11),(0x1481de,5,12),(0xa41e5,6,6),(0x1482e5,6,7),(0x14826f,6,8),(0x14818c,6,9),(0x148378,6,10),(0x148275,6,11),(0x1482b0,6,12),(0xa4252,7,7),(0x14831e,7,8),(0x1481cd,7,9),(0x148211,7,10),(0x1481f2,7,11),(0x1480f7,7,12),(0xa4194,8,8),(0x148287,8,9),(0x148239,8,10),(0x148292,8,11),(0x1481fc,8,12),(0xa4206,9,9),(0x14822c,9,10),(0x148315,9,11),(0x148368,9,12),(0xa41c4,10,10),(0x1482bb,10,11),(0x14837e,10,12),(0xa417b,11,11),(0x14835b,11,12),(0xa4222,12,12),(0xe1e99627,12,35),(0x383dea80,12,53),(0x23ae247,13,33),(0x1b06d75e,13,49),(0x72a7af4,14,34),(0xa3caf3f,14,49),(0x3c0158d,14,51),(0x3364c150,15,35),(0x3b4fd34,16,35),(0x2980c33,18,53),(0x296f6240,24,34),(0x20dc60dc,24,36),(0x1623b33,24,39),(0x9ee38d5,24,44),(0x180f39d7,24,46),(0x1613236a,24,48),(0x272d3784,24,49),(0x3e81e546,25,35),(0x256975b6,26,35),(0x53a373,26,39),(0xd72052,26,44),(0x176b04d3,26,46),(0x4040928,26,51),(0x1455eec,29,29),(0xee73383,29,48),(0xdb2fe21,29,49),(0x3a11f7a,29,53),(0x6f8a5cef,32,35),(0x7face83a,32,36),(0x101d971f,32,44),(0x585108f9,32,46),(0x1c2d5d67,32,48),(0xd5a5e43,32,49),(0x12bfea1a,33,53),(0xdfdc8f2,34,34),(0x1276819c,34,50),(0x4c4ccfc6,35,44),(0x10b1584d0,35,46),(0x5c3fa758,35,49),(0x8d8613d6,35,52),(0xb0a1910c,35,53),(0x1008db0ed,36,44),(0x2e78f808,36,45),(0x8fef953a,36,46),(0x1db94651,36,52),(0x1778d63,44,44),(0x16ad6a47,44,45),(0x210235a6,44,52),(0x3213dc1,44,53),(0x246e802a,45,46),(0x22a2d34e,46,50),(0x109476b,46,52),(0xfca6e568,46,53),(0x31b2a3a7,47,51),(0x16132198,47,53),(0x649d7cf,48,51),(0x36c7c52b,49,49),(0x7cc23f3f,49,50),(0x1e0177b4,49,51),(0x14186770,49,53),(0x8bc1a5ba,50,50),(0x292e299,51,52),(0x329ebf8c,52,53),(0x3ec60cd,53,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x7ed84,![22,2,15,-11,-21,20,-32,31,21,15,-40,-9,-35]),(0x7fec8,![8,-11,-40,29,9,6,19,29,5,-28,4,-12,-25]),(0x2dc2063,![2,-1,-2,-4,1,0,2,-4,2,1,1,-1,-3]),(0x266ace4,![1,0,2,-1,0,3,1,-1,-1,-3,-1,-4,1])]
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
theorem conclusion : AffineWireTree.Solves t10803 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10803

namespace W113Vega13.C00.N10805
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10805
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10805.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x38ba5bf0495713fec,0x1002100111100,[.raw 2 0x1fdf55f 25 0xa36053505320a310f2e021d021a02180211020e1915013002]⟩,⟨2,0x126f45f8076914c640,0x1000120111100,[.raw 2 0x1fdf55f 8 0x136022404013002]⟩,⟨2,0x38c448b430efd03b2,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13202013002]⟩,⟨2,0xfc5baedc271b06e0c,0x1001010111200,[.raw 2 0x1f7757f 6 0x13602012f02]⟩,⟨2,0xa51d95dd2532a3824,0x110100201100,[.raw 2 0x35dff5f 22 0x13502012a01290128012701261421141a461901af11]⟩,⟨2,0xa558248079ff0091c,0x2100100111100,[.raw 2 0x37df55f 6 0x13202012b02]⟩,⟨2,0xffee99b5df161f10,0x1021011000011,[.raw 2 0x1f75ff5 8 0x12b020135020404]⟩,⟨2,0xa6ea8a61e39241e1c,0x1001010111002,[.raw 2 0x1f7757f 6 0x12d02012f02]⟩,⟨2,0x217046518cf0596b4,0x1001011210011,[.raw 2 0x1f75df5 22 0x12a01290128012701261421141a461901af11013502]⟩,⟨2,0xa9d7cc97c51b63e30,0x110211000111,[.raw 2 0x35f5fd5 10 0x133012f012d06012e02]⟩,⟨2,0x79a7df649731c500a,0x110101000112,[.raw 2 0x35ddfd7 6 0x12f02012d02]⟩,⟨2,0x3b06e4edc8a48b52c,0x120100111100,[.raw 2 0x37df55f 8 0x135020404012b02]⟩,⟨2,0x3b76b9d8ddec7aa08,0x110101000211,[.raw 2 0x35ddff5 6 0x12f02013602]⟩,⟨2,0x7c0f9eb89b6e3c32,0x110201000111,[.raw 2 0x35fdfd5 10 0x12f020133012e012d06]⟩,⟨2,0x1e0fe3ec001bdf9c,0x1001020111001,[.raw 2 0x1f7f57d 6 0x12d02013302]⟩,⟨2,0x102191006ecfbc1aa,0x1001200111001,[.raw 2 0x1f7f57d 10 0x12f012e012d06013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10805.length) := [(0x5292afe7e48651380c,3,13),(0x4e72bddbc24ddc2de0,3,25),(0x1222f3d4cda998ee4,3,40),(0x5a1ebbbdecf4cdde0,13,32),(0x70a2691ad27c25144,13,44),(0x24748340bde3eaec70,13,46),(0x436d0bd8f8951e0e8,14,14),(0x777623beeb408e142,14,48),(0xa8b90630a4a9a993e,14,53),(0x265e65559cfb45614a,15,46),(0xda71149578858d1a0,15,53),(0x16844c88bce7424a78,16,35),(0xfd0e27d89b367d1c6,16,49),(0x1a66fbeb7aabc2f266,16,54),(0x3dc02c04bed1cafda,17,50),(0x9135b67fc719de28c,17,51),(0x7ec73b93c30d5e5c,18,35),(0x13f69343d7d0c0522c,19,54),(0x59060d511a60c7c26,22,52),(0x1cbf47b6e2b7e5be3c,23,36),(0x1351cc1b85c515358c,23,46),(0x8ce29d1fbb30ab664,24,24),(0x566d65cd88397726c,24,26),(0x176dec502335103190,24,34),(0x20512dc8eeaf3350f8,24,46),(0xe66b5caf4c8a3a4a,24,49),(0x482e7130fb043bcea6,24,53),(0xa1d34d44af5778018,25,25),(0x149586d17352579d54,25,26),(0x2299d0ce6c44f9f2c,25,35),(0x1f9b3b9ee796b3d0,25,39),(0x13793e9ea087df61e6,25,44),(0x1f8da00b4db6c14ab0,25,46),(0x19c2fd1c49c88f5702,25,49),(0x1b5bfaf5a5fe98fd12,25,54),(0x2a3cdcfac05ec15aa4,26,36),(0x5328582062df34a0,26,39),(0x2a6bda9c50ba3dea6,26,50),(0x1c5991991b90ef90f6,26,53),(0xc91e1c034adc9cb84,27,51),(0x27945158c6b26a3310,27,53),(0x2415d7f1d50a147a34,29,50),(0x3494f11498ca1d568,30,31),(0x1e882a114186925640,30,35),(0xd3a6db6b0f4a19c34,31,31),(0x4b551494f84c51ee90,31,36),(0xf28955a5da9d1f7cc,32,33),(0x40afb39a4428b34a70,32,35),(0x6364d86d28ca2bdad0,32,36),(0x2a957e112544cada42,32,44),(0x5cf85c90a2eccd9f02,32,46),(0x5e91a07e54e5d6b958,33,35),(0x33074d69ab9fad1fc4,33,36),(0x4de1da766924ce7d0,33,43),(0x1512fbd66128844fb2,33,44),(0x30a8599867692b8284,33,46),(0x2a38e54783b2d51be4,33,50),(0x426ea96d572669c10,35,39),(0x952f6a2def5578a2a,35,40),(0x39bed0cb7914b22920,35,52),(0x2c47c06a67f01111,38,46),(0x1ecc1f8ed66367fa6,39,49),(0x2994f7b151ffde45f,39,50),(0x810c8803767de0d5,39,51),(0x1871147b7a94f97e,39,52),(0x4404ab7e0ebcea366,39,54),(0x1989fcca30a77d8ac,42,49),(0x1857897b7fdcfb1654,43,49),(0x17f61a6aaaa46ba008,44,44),(0x211314eb24fd313c5,44,52),(0x5023e0a0ed21de2638,44,54),(0x262ad9073517ff81ec,47,51),(0x32eba70f041195ba7,49,49),(0x440a774c86bbf0a83a,50,50),(0x1c04bf9233adc93f58,51,53),(0x42857d5cd4189d3779,52,52)]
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
theorem conclusion : AffineWireTree.Solves t10805 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10805

namespace W113Vega13.C00.N10806
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10806
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10806.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x20585c19d6b30c,0x112011000011,[.raw 2 0x35f5ff5 8 0x13002012e020204]⟩,⟨2,0xe6eb73b5caf08,0x112011000111,[.raw 2 0x35f5fd5 8 0x130020204012e02]⟩,⟨2,0xe588056332c98,0x110211000111,[.raw 2 0x35f5fd5 10 0x133012f012d06012e02]⟩,⟨2,0x1404cbc434c4d6,0x1002100111100,[.raw 2 0x1fdf55f 8 0x12e020204013002]⟩,⟨2,0x4e8d38ebea912,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13202013002]⟩,⟨2,0xee662b959b260,0x211011000011,[.raw 2 0x3d75ff5 6 0x13002013202]⟩,⟨2,0x434383de98866c,0x110100201100,[.raw 2 0x35dff5f 22 0x13502012a01290128012701261421141a461901af11]⟩,⟨2,0xbedb3a23d68fc,0x1001210111000,[.raw 2 0x1f7757f 10 0x133012e012d06012f02]⟩,⟨2,0x14e0bb668d04cc,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013602]⟩,⟨2,0xa9243f6cf4306,0x1001010211001,[.raw 2 0x1f77d7d 29 0x12d0205360f35283305321431142e4623021d04130211020e0a012d19]⟩,⟨2,0x24beb6c4498dda,0x1001010111002,[.raw 2 0x1f7757f 6 0x12d02012f02]⟩,⟨2,0x4c7426dc9903a,0x110101000112,[.raw 2 0x35ddfd7 6 0x12f02012d02]⟩,⟨2,0xe795f7fe06ad0,0x1021011000011,[.raw 2 0x1f75ff5 8 0x12b020135020404]⟩,⟨2,0x299b041b947720,0x110201000011,[.raw 2 0x35fdff5 22 0x13602012a01290128012701261421141a461801af11]⟩,⟨2,0x5e7e0866535de,0x110101000012,[.raw 2 0x35ddff7 8 0x13602012d020204]⟩,⟨2,0x1f69dca5630bf0,0x120100111100,[.raw 2 0x37df55f 8 0x135020404012b02]⟩,⟨2,0x59b1fa2d0cb0c,0x110201000111,[.raw 2 0x35fdfd5 10 0x12f020133012e012d06]⟩,⟨2,0xc7daf6e43bff6,0x1001011210011,[.raw 2 0x1f75df5 22 0x12a01290128012701261421141a461901af11013502]⟩,⟨2,0x36eb4eb1eca2a,0x1021011010011,[.raw 2 0x1f75df5 17 0x531052c022002190218040d0a0d013502]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10806.length) := [(0x7006b9338bfb60,3,13),(0x3b02f67e877208,3,15),(0x2bd080db655766c,3,25),(0xb7ef6110997af0,3,32),(0x21e2801aed580c,3,33),(0xac403964dedb7e,3,50),(0x78f9730b62a28c,6,26),(0x13076f5cc7f1b0,6,29),(0x5492852e8168,13,29),(0x138fa6ff90d500,13,46),(0x54656cfdc60c86,13,48),(0x127e78386fc372,13,54),(0x11bd95dc083e50,14,14),(0x1685dcde231820,14,29),(0x1b317ae65b1a3c,14,49),(0x3da4b994214622,14,50),(0x21e78e29514e04,14,53),(0x1d5040bd7a86c,15,35),(0xf5e9d0b4fa28e,15,45),(0x1aea5f9e18b8c4,17,25),(0x6552bec034904,22,51),(0x658d440ef35bc,23,24),(0x2a8b45db313fcc,24,24),(0x13af5cc43b9394,24,31),(0x5714149d8e5694,24,36),(0x601dbe2b6d8ec,24,39),(0xbe6e1adccf656,24,43),(0x100bac071d14f0,24,44),(0x4b672e5468786c,24,49),(0x14d433800e9182,24,52),(0x40d719096d49d4,25,26),(0x4662985a7d6,25,39),(0x88306c66ca25b6,25,49),(0xd260348aed4d0,25,53),(0x5576593e9df978,25,54),(0x22733eadc62be6,26,50),(0x297f23681c1ba8,26,51),(0x3eb57d7c21427c,26,52),(0xf47cbaf5ba7da,29,48),(0x2b34869a742bbc,30,35),(0x4fd0a479c91394,31,35),(0x8cc46e3feea242,31,44),(0x32c01fa8c6c554,31,49),(0x16d94d09895b0,32,32),(0x43bb992b8ffde8,32,33),(0x1054474ce0e64,32,35),(0x22733eadc62be6,32,44),(0x19e00aea664c0e,32,45),(0xce141071735ff0,32,46),(0x5efb0e56651aee,32,52),(0xc3d31058436246,32,53),(0x355ad57c7dd48,33,33),(0x30cd87a3251538,33,35),(0x9d114f3aef3bb0,33,50),(0x11aac8a9cffe24c,33,54),(0xad666177a27d3e,35,51),(0x3e17a7e240af1c,36,45),(0x12b3eebc0becea1,44,45),(0x648cb0ce92cf46,44,51),(0xac403964dedb7e,44,52),(0x591fd53c72f0b7,45,46),(0x1a23f1bdccad6ba,45,53),(0xac403964dedb7e,48,49),(0xb12b1f83195e6d,48,51),(0xb6dd4d2423c8d1,49,51),(0x2b526b165bbc4a3,51,53),(0x5c348c7b24e0ad,52,52),(0x11dd1a3bb959ab2,52,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x19ddfc875303c4,![2,-2,-1,-2,0,1,-3,2,0,0,1,1,-4]),(0xadbc94111b0c,![2,15,18,2,-29,-40,0,6,5,-13,35,35,-4])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 79
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t10806 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10806

namespace W113Vega13.C00.N10808
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10808
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10808.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x2d9dc,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13202013002]⟩,⟨2,33309,0x2100100111100,[.raw 2 0x37df55f 6 0x13202012b02]⟩,⟨2,0x2b67e,0x1001010111002,[.raw 2 0x1f7757f 6 0x12d02012f02]⟩,⟨2,61219,0x1001210111000,[.raw 2 0x1f7757f 8 0x12e020704012f02]⟩,⟨2,0x2be90,0x112011000011,[.raw 2 0x35f5ff5 8 0x13002012e020204]⟩,⟨2,35112,0x211011000011,[.raw 2 0x3d75ff5 6 0x13002013202]⟩,⟨2,0x1e126,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013202]⟩,⟨2,0x306da,0x110101000112,[.raw 2 0x35ddfd7 6 0x12f02012d02]⟩,⟨2,4334,0x110201000111,[.raw 2 0x35fdfd5 8 0x12f02012e020704]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10808.length) := [(1983,0,0),(3038,0,1),(3487,0,2),(2109,0,3),(3116,0,4),(3094,0,5),(2984,0,6),(2841,0,7),(3143,0,8),(3733,0,9),(2503,0,10),(4506,0,11),(2541,0,12),(0x6822b,0,51),(1531,1,1),(2863,1,2),(3451,1,3),(0xf3270,1,4),(3240,1,5),(2971,1,6),(3314,1,7),(3191,1,8),(2806,1,9),(3322,1,10),(2577,1,11),(3086,1,12),(0x2ed8c,1,13),(0x21108,1,14),(0x49e63,1,24),(0x35d69,1,32),(0x94e04,1,45),(0xab7bf,1,53),(1220,2,2),(3630,2,3),(2785,2,4),(3837,2,5),(1808,2,6),(4130,2,7),(3849,2,8),(2430,2,9),(3326,2,10),(2123,2,11),(2092,2,12),(0x1de5f9,2,52),(1730,3,3),(3063,3,4),(2721,3,5),(3914,3,6),(2884,3,7),(2675,3,8),(3354,3,9),(3256,3,10),(2637,3,11),(4172,3,12),(0x2eae58,3,35),(1737,4,4),(2744,4,5),(3895,4,6),(2487,4,7),(2783,4,8),(3018,4,9),(3475,4,10),(3640,4,11),(3525,4,12),(0x35b509,4,35),(0x1e2d7a,4,36),(0x24e1bd,4,46),(0x1a88d7,4,47),(0x48ff5f,4,48),(1602,5,5),(2811,5,6),(3356,5,7),(3202,5,8),(3683,5,9),(2554,5,10),(3323,5,11),(2929,5,12),(1961,6,6),(2546,6,7),(2837,6,8),(2125,6,9),(4211,6,10),(2710,6,11),(3748,6,12),(0x2f6d6,6,35),(1856,7,7),(3288,7,8),(3720,7,9),(2438,7,10),(2865,7,11),(2932,7,12),(1632,8,8),(3653,8,9),(2572,8,10),(3461,8,11),(2883,8,12),(1270,9,9),(3269,9,10),(2796,9,11),(2178,9,12),(1686,10,10),(3211,10,11),(4186,10,12),(2149,11,11),(2145,11,12),(0x470aa,11,53),(1922,12,12),(0x2df885,12,35),(10856,13,29),(0x2d462,13,35),(0x2c063,13,36),(0x368f7,13,52),(0x5d4f4,14,34),(0x57e4e,14,49),(75858,14,51),(63655,14,53),(0x2fe68,15,44),(0x2174c,18,52),(68836,19,49),(57336,23,52),(34345,24,34),(0xcf0bc,24,35),(0xdbddc,24,36),(9674,24,39),(0x6e369,24,44),(0x26708,24,49),(0x1f95d,24,52),(13350,25,26),(0x4e810,25,34),(0x180451,25,35),(0xf7323,25,44),(0x97524,25,46),(0x58c88,25,49),(0x59dc3,25,50),(6175,26,49),(0xa4f2e,26,50),(9534,29,32),(11972,29,49),(0x2f61c,29,51),(0x19cf7,29,53),(0x1af398,32,35),(0x25b7a7,32,36),(0xd9e3f,32,44),(0x302bb,33,49),(0x215df,33,52),(0x6129e,34,51),(0x8288c,34,53),(0xee7e3,35,36),(0xc53b4,35,44),(0x5e38f,35,51),(0xc15e1,35,53),(0x21d50c,36,44),(0x12938a,36,45),(930,40,52),(0xd19e2,44,45),(0x3a6a2,44,53),(0x32877,45,52),(0x16cf49,46,53),(0x463cd,47,49),(0xa7f87,47,51),(0x1067c4,48,53),(0x470ff,49,49),(0xcb026,49,50),(0x94fcd,49,51),(0x21a3bc,50,50),(0x5946d,50,51),(0x171fbf,50,52),(0x174119,52,52)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(2,![27,-4,22,-28,-18,17,-40,21,18,21,-32,21,-40]),(1256,![27,-11,-25,-14,20,-5,12,-23,-2,-5,7,40,-8]),(0x210ce,![1,1,-2,2,3,-2,4,-3,-2,-1,1,1,3]),(352,![16,-11,-40,18,8,11,-16,9,11,-31,21,-16,-18])]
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
theorem conclusion : AffineWireTree.Solves t10808 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10808

namespace W113Vega13.C00.N10810
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10810
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10810.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x18c0387771506,0x1000120111100,[.raw 2 0x1fdf55f 8 0x136022404013002]⟩,⟨2,0x1c2b717100dc8,0x1001010111002,[.raw 2 0x1f7757f 6 0x12d02012f02]⟩,⟨2,0x9c10605902c4,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13202013002]⟩,⟨2,0x34088fbccc5a,0x211011000011,[.raw 2 0x3d75ff5 6 0x13002013202]⟩,⟨2,0xb433640c627c,0x112011000011,[.raw 2 0x35f5ff5 8 0x13002012e020204]⟩,⟨2,0x5762e241cf70,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013202]⟩,⟨2,0xdafb59b23916,0x2100100111100,[.raw 2 0x37df55f 6 0x13202012b02]⟩,⟨2,0x1be37d894e07e,0x1001010111200,[.raw 2 0x1f7757f 6 0x13602012f02]⟩,⟨2,0x1a73a98e7510,0x1001200111000,[.raw 2 0x1f7f57f 10 0x12e020133012f012d06]⟩,⟨2,0xfdc667a9ed32,0x110101000112,[.raw 2 0x35ddfd7 6 0x12f02012d02]⟩,⟨2,0xc760a05a0514,0x110211000111,[.raw 2 0x35f5fd5 10 0x133012f012d06012e02]⟩,⟨2,0x1442f90c2b8c,0x110211001111,[.raw 2 0x35f5f55 22 0x12a01290128012701261421461f141a01af11013502]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10810.length) := [(0x368686d49b45c,3,13),(0x41d43b9dbf290,3,25),(0x9cc8f948f7c68,3,32),(0x1230f2bbd81f8,13,32),(0x8707f9f80524,13,33),(0x82d9bc3b1cde6,13,46),(0xcb7189bd52c4,14,14),(0x2e500bb206fe0,14,48),(0x721df1d8262a,14,49),(0x17fb4f16eb0f0,14,53),(0x3cf746200c734,15,44),(0x23ce84841db0,16,49),(0x2068511c06068,17,36),(0x4733938607f0,17,50),(0x10c5e6da5a392,17,53),(0x148725da7774,18,36),(0x242b56b1d53c0,19,50),(0x1d3b828b8fb7c,22,36),(0xca19928d2e3c,23,36),(0x1e9b58dae94c,24,24),(0x3d9153e270d78,24,31),(0xa9415dbf534f0,24,34),(0xa6f14448c691a,24,53),(0x184f3925d5104,25,25),(0x185d2ea689f68,25,32),(0xd7c9506f1034,25,33),(0xb191d0ffd701e,25,44),(0x29b93d9c4dbfe,25,46),(0xa331e1955afe,25,49),(0x2a46b2ce00504,25,50),(0x94a050c751994,26,35),(0x56ad837213c0,26,54),(0x359a4af35ef52,27,53),(0x4220d35615ef0,28,36),(0x1b6142a00ec04,30,35),(0x1e0491c8709dc,31,31),(0x4aae60087e944,31,34),(0x2e193ae420204,31,44),(0xdf580b4e64,32,32),(0xd7c9506f1034,32,33),(0x8d19591db40b0,32,36),(0x46e2404ba7116,32,44),(0x692f7113a2e46,32,46),(0xeeade88acebc,32,52),(0x8b7bbf513b7c8,33,35),(0x23696c71cddd8,33,36),(0x1fc9bd8594eea,33,43),(0x21b774915a882,33,44),(0xad069c607b24,33,46),(0x6fea76b48ec6c,33,50),(0x32aa3912f628e,33,53),(0x149520f067504,35,38),(0xa3403e3ea20,35,39),(0x3602d4e401ba,35,40),(0x13be74a6fb6e6,35,41),(0x65a5936ec148,35,42),(0x133b2f1ec44a,36,38),(0x801164941a10,36,39),(0x1443901f2bc94,36,44),(0x4122f5cb75b,39,49),(0xecb500880ee9,39,54),(0x7a6d636ba53,40,49),(0x1b94cf3fc9b8,42,49),(0x37343805b6d84,43,49),(0x34165d76d26e5,44,44),(0x25687c0673cca,44,54),(0x50d8b90fae8f2,46,54),(0x171dad0d4974c1,47,51),(0x7f3d099fd9dae,48,48),(0x1e82a190970ea,50,50),(0x577cd88c3450b,52,52)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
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
theorem conclusion : AffineWireTree.Solves t10810 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10810

namespace W113Vega13.C00.N10812
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10812
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10812.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0xaccc820,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13202013002]⟩,⟨2,0x1b5ddf20,0x1001010111002,[.raw 2 0x1f7757f 6 0x12d02012f02]⟩,⟨2,0x4d94c1a,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013602]⟩,⟨2,0x1383a9ac,0x1000120111100,[.raw 2 0x1fdf55f 6 0x13702013002]⟩,⟨2,0xc23c97c,0x112011000011,[.raw 2 0x35f5ff5 8 0x13002012e020204]⟩,⟨2,0xf6bc2d8,0x111021000011,[.raw 2 0x357dff5 6 0x13002013702]⟩,⟨2,0x4802df2,0x110101000112,[.raw 2 0x35ddfd7 6 0x12f02012d02]⟩,⟨2,0xd73b2d0,0x110201000011,[.raw 2 0x35fdff5 22 0x13602012a01290128012701261421141a461801af11]⟩,⟨2,0x49b032,0x110201000111,[.raw 2 0x35fdfd5 10 0x12f0201370130012e06]⟩,⟨2,0x71c8b2e,0x112011000111,[.raw 2 0x35f5fd5 8 0x130020204012e02]⟩,⟨2,0x2dfdcbc,0x110211001111,[.raw 2 0x35f5f55 22 0x12a01290128012701261421461f141a01af11013502]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10812.length) := [(0x41ba70c,1,32),(0x34788a46,2,49),(0x1fdfdb890,3,3),(0x6a341bdc,3,13),(0x4e1eaf48,3,46),(0x54f7e42e,4,44),(0x2543ec406,4,54),(0x188a0ecc,6,13),(0x53b3862c,12,33),(0xa014464,13,25),(0x882e918,13,32),(0x528b418,13,33),(0x6e664d24,13,35),(0x1466bfca,13,44),(0x9829098,13,46),(0x9e83dbc,13,50),(0x181ebbe,13,54),(0x118fd5d8,14,14),(0xa7e820e,14,50),(0xa89dfdc,14,51),(0x41f2c6b4,14,53),(0xc961464,17,25),(0x1d8fcc0e,22,51),(0x253bdb6e,22,55),(0x455e7dc,24,24),(0x30c139b6,24,52),(0x56dfdc24,24,55),(0xee8054c,25,32),(0x1873c768,25,33),(0x60b14b20,25,35),(0x3f85cb38,25,44),(0x29b8f096,25,46),(0x102d1f12,25,49),(0x303bb750,25,50),(0x1dc92242,25,53),(0x9e470204,26,35),(0x150876,26,39),(0x143c86c4,30,35),(0x3e57c82e,31,48),(0x1b7ce2e4,31,49),(0xfba59e8,32,32),(0xa3909cc,32,33),(0x4a062d28,32,36),(0x4552a57c,32,44),(0x4552a57c,32,50),(0x1300c978,32,55),(0x18bd0b38,33,35),(0xcabdeb4,33,44),(0x13065a0a,33,49),(0x3b2f1ba2,33,50),(0x87c0c56,33,51),(0x35008fb8,33,53),(0x96ae3e72,34,55),(0x2e583a2,35,38),(0x8e92150,35,39),(0xf265522,35,40),(0x34b15f4c,36,45),(0x64402dc9,44,45),(0x9e7e7cc,44,48),(0xbb4d7c2a,44,55),(0x1a58afa6,45,52),(0x4f4bad17,45,54),(0xef8e86a,46,52),(0x802cc8da,46,55),(0x1fbcde9a,47,51),(0xf12984b,48,48),(0x61b21cac,48,49),(0x1a58afa6,49,51),(0x13f9e747,49,55),(0x50247c9b,52,52),(0x2869c49a,52,53),(0xb34ca41,53,55),(0x27c8b0aa,55,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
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
theorem conclusion : AffineWireTree.Solves t10812 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10812

namespace W113Vega13.C00.N10814
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10814
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10814.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0xb7758ef8f5dbbdd0a,0x112011000011,[.raw 2 0x35f5ff5 23 0x130020537053505320531052c0220021a041802110f13]⟩,⟨2,0x3b8ec914643587482,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013602]⟩,⟨2,0x10e630cc90417b9336,0x1001010111002,[.raw 2 0x1f7757f 6 0x12d02012f02]⟩,⟨2,0x918374ef84363052a,0x211001000011,[.raw 2 0x3d7dff5 10 0x1370201330132012d06]⟩,⟨2,0xed4381c5420b55d16,0x112001000011,[.raw 2 0x35fdff5 22 0x13702012a01290128012701261421141a461801af11]⟩,⟨2,0x55600f89d31b6e8b8,0x11011200011,[.raw 2 0x3d75ff5 29 0xf340f3114300a2d052c052b14230a22041e02190216020f1e19013202]⟩,⟨2,0x33610aa82db1650b0,0x1002100111100,[.raw 2 0x1fdf55f 23 0x537053505320531052c0220021a041802110f13013002]⟩,⟨2,0x1a4f34234e5391404,0x1001200111001,[.raw 2 0x1f7f57d 10 0x12f012e012d06013302]⟩,⟨2,0xd464e529d7fb3360,0x1001020111001,[.raw 2 0x1f7f57d 6 0x12d02013302]⟩,⟨2,0x811930092dcf81c9e,0x2100100111100,[.raw 2 0x37df55f 6 0x13202012b02]⟩,⟨2,0x1c2c01d2ae6256c04,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13202013002]⟩,⟨2,0x313916b5cdb38604a,0x1001210111000,[.raw 2 0x1f7757f 10 0x133012e012d06012f02]⟩,⟨2,0x5e6d361113b6e31ee,0x110201000111,[.raw 2 0x35fdfd5 10 0x12f020133012e012d06]⟩,⟨2,0x9e893e3d8fe117444,0x110201000011,[.raw 2 0x35fdff5 22 0x13602012a01290128012701261421141a461801af11]⟩,⟨2,0x889da9e65fb6bc10,0x1100200111100,[.raw 2 0x17ff55f 25 0x1320205361e3405331e311e30052d1e2c01290a1f0c183c15]⟩,⟨2,0x2d7587fe8348ec46e,0x110201001011,[.raw 2 0x35fdf75 14 0x13602030401350133012d020208]⟩,⟨2,0x163c62d2abaebb32c,0x110211001110,[.raw 2 0x35f5f57 12 0x1330203040135012f012d06]⟩,⟨2,0x33358ed0da50023a2,0x110211001111,[.raw 2 0x35f5f55 22 0x12a01290128012701261421461f141a01af11013502]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10814.length) := [(0x4291f4b9f42fc75ac,13,13),(0x924bed1e4661600f0,13,32),(0xe592be1bba25101b2,13,50),(0x2a4db8d7895f5ec0c2,13,55),(0x946e37997729f8dee,13,56),(0x5a0d111dcbe4d42ec,14,53),(0xb660589512beba9fc,14,55),(0xe877aa4ecf952ab38,15,31),(0x295a44dbdee16d15aa,15,44),(0xd743e6ea2e2502360,15,50),(0x2356d566964c33ef80,15,54),(0x69b7a19112a5ef588,16,31),(0x1d7633b4e9dd80808,16,32),(0x3b839ff5ae18fe90,16,50),(0x1441cee548a6b1c4e0,17,50),(0x2feca21eea37ae764,17,53),(0x251557438fa428a4,18,32),(0x8335149b391464c34,18,52),(0x2103ab8fd99e235bc2,18,56),(0x314375ff5abfe235c,19,50),(0x82b2c735a0ca2bdc0,19,56),(0xdd362291c3a158c78,20,36),(0x2e1553d5c096b671be,20,56),(0x22ffb525c5c66997c,21,35),(0xdfb0ada4e61a7e44e,21,49),(0x17d2f0c5758bf6b912,21,56),(0x31e4b9e582a93e7088,22,35),(0x8ee328413e8f08616,22,56),(0x4a2d35c3db933cb38,23,52),(0xc4e9b7a41c14ae4e4,24,24),(0x1dfa8927f27f55540,24,31),(0x136b092f30cdb82e0,24,39),(0x1fe8e36f996900c5e,24,49),(0x226534277099bc51d2,24,52),(0x1611ef8f2b4ac74eec,25,32),(0x94308f0831e7fcef8,25,33),(0x44f3cfdb0844177750,25,44),(0x8bb1503cb0c453f4,25,56),(0x4021e647150831478,26,35),(0x13717ee649aca51dee,27,49),(0xe0e10bb07059b609c,27,51),(0xd390e6e85e7933dd6,27,54),(0x20e885dc7dbc678414,27,55),(0x371fabe2e534b30d2c,29,54),(0x3b839ff5ae18fe90,30,44),(0xe753061b7e1945b4,31,31),(0x14ffee216d6ca39258,31,34),(0x259e83d94e09403a76,31,44),(0x129596da88989e14a4,32,32),(0x74bc5fb9ee907078c,32,33),(0xae95fe5a64728306,32,39),(0x531abe6dc760d07124,32,44),(0xf6d68fd2e521c649e,32,50),(0x63e63a92236fbf611c,33,35),(0x1a4c01187b097667c8,33,50),(0x47d659b6f0bb745dc6,33,54),(0x228319c017ee22f116,33,56),(0x4d7127be21856c72,35,38),(0x9b6161122f1b03e40,35,39),(0x49f9c422f9c5e8c10,35,40),(0x10b50e05bf0fe82f48,35,41),(0x729fb547907b0f038,36,38),(0x12f74ecaf9ccd4bec,36,40),(0xd4db4ebfae9f6e9d,38,49),(0x1cdad2c9ce16de878,38,53),(0x1845cb7afd0126398,40,45),(0xb4373770ef223de5,41,49),(0x116ef81fb4857cd90,41,56),(0x6a327294ebfd99b0,42,51),(0x1e052a34b1d17c465b,43,44),(0x2c3ee4a7472333fcff,44,44),(0x2ae3f36523e060d59,46,56),(0x19e013c7bf738c167d,52,52)]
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
theorem conclusion : AffineWireTree.Solves t10814 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10814

namespace W113Vega13.C00.N10815
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10815
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10815.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x57232d014,0x1002100111100,[.raw 2 0x1fdf55f 23 0x537053505320531052c0220021a041802110f13013002]⟩,⟨2,0x16a6da9cc,0x112011000011,[.raw 2 0x35f5ff5 23 0x130020537053505320531052c0220021a041802110f13]⟩,⟨2,0x8691fe2ac,0x1002110111100,[.raw 2 0x1fd755f 22 0x12a01290128012701261421141a461801af11013702]⟩,⟨2,0x47e8b0fc8,0x110211000111,[.raw 2 0x35f5fd5 10 0x133012f012d06012e02]⟩,⟨2,0x5bc4cb8d4,0x1001210111000,[.raw 2 0x1f7757f 10 0x133012e012d06012f02]⟩,⟨2,0x48d3d6e5c,0x112011000111,[.raw 2 0x35f5fd5 8 0x130020204012e02]⟩,⟨2,0xe0dea09fc,0x120100111100,[.raw 2 0x37df55f 8 0x138020404012b02]⟩,⟨2,0xf1c66ed6c,0x1001011210011,[.raw 2 0x1f75df5 22 0x12a01290128012701261421141a461901af11013802]⟩,⟨2,0x57cbc5d00,0x1021011000011,[.raw 2 0x1f75ff5 8 0x12b020138020404]⟩,⟨2,0x1328266ecc,0x110201000011,[.raw 2 0x35fdff5 22 0x13602012a01290128012701261421141a461801af11]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10815.length) := [(0xdda027208,2,44),(0x3fec5572c0,3,13),(0x2211365b04,3,24),(0x123b0fef7c,3,25),(0x3aa5a50bd8,3,33),(0x88cb4da64e,3,49),(0x1f07e9822c,3,50),(0x187f8f01a0,4,32),(0x7e5a518,4,40),(0x18a7e6593c,4,54),(0x38ead9f648,6,24),(0x126a606568,6,25),(0x6a88a1b5d8,6,26),(0x335121e844,6,33),(0x7e40ea8b48,7,44),(0x295e0d4b8,13,31),(0x41182ca3e,13,45),(0x2788f45e0c,13,50),(0x8838dc10c,13,54),(0x1c4c98b698,13,55),(0x4a9595204,14,26),(0x1261e056d2,14,44),(0x1407ab1074,14,51),(0x1678b74ee8,14,55),(0x221c4cc6cc,15,35),(0x452f8734c,15,45),(0xa2fd5d61a,16,45),(0x259b1102a,17,25),(0x255a8e630,23,25),(0xca41c6f00,24,24),(0x9fe16b5cc,24,35),(0x17940a96,24,39),(0x5d1cabbf2,24,50),(0xae182d438,25,25),(0xb638d96,25,31),(0xa463f01d4,25,33),(0x2c4e68351,25,43),(0x31b542518,25,49),(0xa5aba1acb,25,52),(0x2d8fa461e7,25,54),(0x5ca2f65951,25,55),(0x3393ddb34,26,31),(0x551e9eb72c,26,35),(0x4c6da22d80,26,36),(0x247c5d5282,26,50),(0xe82ce4966,29,45),(0x4318b64058,31,35),(0x5d36062be,31,44),(0x3c22969e8,31,49),(0x9bf6cbe84,31,51),(0x9c6dbb8a8,32,32),(0x3261f2f34,32,33),(0x206926972c,32,45),(0x1851dfbc68,32,46),(0x247c5d5282,32,50),(0x1610d5f75c,32,52),(0xfd9ec7140,32,53),(0x2ab6096600,32,55),(0xd4ecbede0,32,56),(0x672aa6608,33,35),(0x111c27a65a,33,45),(0xf67548898,33,50),(0x5e50216d22,33,54),(0x99589cca6,33,55),(0x284e8290da,35,44),(0x245bebe78e,35,49),(0x2baf572df5,44,45),(0x2d296f3235,45,46),(0xa284186e7,45,51),(0x2baf572df5,49,51),(0x69061b55c,51,54),(0x889eab8318,51,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x3f550e6e8,![3,-3,0,-2,1,2,-4,2,-1,-3,2,2,-3]),(0x71200c5d0,![3,3,-1,-2,-1,-3,0,0,-4,2,2,2,2])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 60
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t10815 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10815

namespace W113Vega13.C00.N10818
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10818
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10818.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x2c4d3,0x1001010111200,[.raw 2 0x1f7757f 6 0x13302012f02]⟩,⟨2,14787,0x110211000111,[.raw 2 0x35f5fd5 8 0x12f020704012e02]⟩,⟨2,0x22ba3,0x12011000011,[.raw 2 0x3df5ff5 12 0x132020133012f012e020b08]⟩,⟨2,48857,0x112011000011,[.raw 2 0x35f5ff5 10 0x130020133012f012e06]⟩,⟨2,12017,0x1002100111100,[.raw 2 0x1fdf55f 10 0x133012f012e06013002]⟩,⟨2,6522,0x1102100111100,[.raw 2 0x17df55f 12 0x133012f012e020b08013202]⟩,⟨2,48578,0x11021000011,[.raw 2 0x3d7dff5 10 0x1320201330224020b06]⟩,⟨2,0x1a840,0x1001010111002,[.raw 2 0x1f7757f 6 0x12d02012f02]⟩,⟨2,0x310b3,0x1000120111100,[.raw 2 0x1fdf55f 8 0x133022404013002]⟩,⟨2,99442,0x1001200111000,[.raw 2 0x1f7f57f 8 0x12e02012f020704]⟩,⟨2,15274,0x1100120111100,[.raw 2 0x17df55f 10 0x1330224020b06013202]⟩,⟨2,24740,0x110101000211,[.raw 2 0x35ddff5 6 0x12f02013302]⟩,⟨2,96590,0x110101000112,[.raw 2 0x35ddfd7 6 0x12f02012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10818.length) := [(23045,0,0),(45503,0,1),(44745,0,2),(44100,0,3),(45595,0,4),(45316,0,5),(45064,0,6),(45511,0,7),(45305,0,8),(45271,0,9),(43815,0,10),(45766,0,11),(45856,0,12),(0x31b69,0,52),(22564,1,1),(44676,1,2),(44747,1,3),(45280,1,4),(45144,1,5),(45410,1,6),(44761,1,7),(45191,1,8),(45234,1,9),(45158,1,10),(45045,1,11),(0x6d078,1,12),(85337,1,15),(0x36d9b,1,32),(90951,1,49),(22316,2,2),(45929,2,3),(45384,2,4),(44776,2,5),(45647,2,6),(44140,2,7),(44817,2,8),(44806,2,9),(46828,2,10),(44353,2,11),(44581,2,12),(22087,3,3),(42759,3,4),(46041,3,5),(44428,3,6),(46357,3,7),(46002,3,8),(46025,3,9),(45111,3,10),(44138,3,11),(0x18e76a,3,12),(0x4e292a,3,35),(0x1ebeb3,3,36),(0xb7701,3,46),(22280,4,4),(46103,4,5),(45249,4,6),(45196,4,7),(46074,4,8),(46000,4,9),(43206,4,10),(45707,4,11),(45307,4,12),(0x2a92a1,4,35),(0x252c92,4,46),(22320,5,5),(45497,5,6),(44518,5,7),(44608,5,8),(44620,5,9),(45780,5,10),(45258,5,11),(45206,5,12),(22634,6,6),(44919,6,7),(45492,6,8),(45519,6,9),(43999,6,10),(45964,6,11),(45522,6,12),(22781,7,7),(44513,7,8),(44546,7,9),(46760,7,10),(43991,7,11),(44806,7,12),(22308,8,8),(44635,8,9),(45782,8,10),(45218,8,11),(45226,8,12),(22315,9,9),(45829,9,10),(45278,9,11),(45216,9,12),(22328,10,10),(44913,10,11),(44821,10,12),(22662,11,11),(69974,11,12),(0x16504a,11,36),(0xea653,11,45),(0x1a913d,11,46),(22538,12,12),(96622,12,29),(0x598c5,12,33),(0x188846,12,52),(0x13c1e0,13,35),(0x20ad3,13,44),(7387,15,39),(0x287aa,15,46),(74852,15,52),(83834,16,34),(72027,16,36),(33632,16,44),(0x34ea5,16,45),(97631,16,49),(0x18c2f,16,51),(28126,18,46),(0x52547,21,35),(0xa9e3e,22,36),(0x772e8,24,46),(1548,25,35),(0x3b85f,25,46),(0xb4b65,26,35),(10814,27,36),(0xa5d03,28,35),(0x3e5a9,28,36),(0x5c3ee,31,36),(0x12b328,32,36),(82177,32,44),(0xa7412,32,46),(0x1a858,32,49),(0x1c983,32,52),(0x71e34,33,35),(0x11cbb2,33,36),(30081,33,46),(0x23b77,33,52),(0x2cc474,34,36),(0x1db95a,34,51),(0x187e7,35,39),(36009,35,40),(0xe2763,35,44),(0xfa962,35,52),(0xb3b85,36,44),(0x125dda,36,47),(11704,38,44),(6225,39,44),(17625,39,49),(0x33040,44,50),(0xb5592,44,52),(24189,45,46),(0xb12d1,46,51),(0x211788,46,52),(0x9d1ee,47,51),(69489,47,52),(59951,49,49),(52263,49,50),(0x48f26,49,51),(0x639bb,49,52)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(27,![21,-13,11,-10,-33,19,-10,26,19,19,-40,-1,-19]),(223,![23,-12,-23,40,1,-12,-5,33,-12,-12,0,0,11]),(28,![40,7,-28,-29,28,-2,14,-14,-2,-2,-26,13,12]),(859,![20,-5,-31,39,40,-24,16,-24,-24,-24,33,-4,0]),(1561,![10,-2,-9,12,-18,-6,-24,40,-6,-6,16,-29,-7]),(1273,![14,-13,-33,-40,-13,9,16,-20,9,9,16,-27,-16]),(0x22d9d,![1,2,2,-2,-4,-2,3,1,-2,-2,4,3,-2])]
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
theorem conclusion : AffineWireTree.Solves t10818 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10818

namespace W113Vega13.C00.N10819
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10819
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10819.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x2e816,0x12011000011,[.raw 2 0x3df5ff5 12 0x132020133012f012e020b08]⟩,⟨2,61153,0x1001010111200,[.raw 2 0x1f7757f 6 0x13302012f02]⟩,⟨2,0x2e4e2,0x1000120111100,[.raw 2 0x1fdf55f 8 0x133022404013002]⟩,⟨2,36650,0x110101000112,[.raw 2 0x35ddfd7 6 0x12f02012d02]⟩,⟨2,27976,0x110211000111,[.raw 2 0x35f5fd5 8 0x12f020704012e02]⟩,⟨2,17425,0x1100120111100,[.raw 2 0x17df55f 10 0x1330224020b06013202]⟩,⟨2,20621,0x1120100111100,[.raw 2 0x17df55f 10 0x134020c020406013202]⟩,⟨2,0x23539,0x1001010111002,[.raw 2 0x1f7757f 6 0x12d02012f02]⟩,⟨2,14067,0x1002100111100,[.raw 2 0x1fdf55f 10 0x133012f012e06013002]⟩,⟨2,64387,0x1001200111000,[.raw 2 0x1f7f57f 8 0x12e02012f020704]⟩,⟨2,50820,0x110201000111,[.raw 2 0x35fdfd5 8 0x12f02012e020704]⟩,⟨2,66825,0x110101000211,[.raw 2 0x35ddff5 6 0x12f02013302]⟩,⟨2,96582,0x110100201100,[.raw 2 0x35dff5f 22 0x13402012a01290128012701261421141a461901af11]⟩,⟨2,18644,0x1021011010011,[.raw 2 0x1f75df5 17 0x531052c022002190218040d0a0d013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10819.length) := [(16472,0,0),(32803,0,1),(33031,0,2),(31852,0,3),(32762,0,4),(32605,0,5),(32779,0,6),(32481,0,7),(32563,0,8),(32677,0,9),(32855,0,10),(31983,0,11),(32954,0,12),(16256,1,1),(32662,1,2),(31811,1,3),(32355,1,4),(32742,1,5),(0x3d956,1,6),(32976,1,7),(32730,1,8),(32684,1,9),(32978,1,10),(31888,1,11),(32647,1,12),(0x50674,1,14),(0x3373c,1,45),(0x4e86a,1,50),(0x118d5b,1,51),(16369,2,2),(32017,2,3),(31707,2,4),(32867,2,5),(32442,2,6),(33834,2,7),(32851,2,8),(32866,2,9),(32406,2,10),(31893,2,11),(32515,2,12),(0xf5753,3,3),(33220,3,4),(32787,3,5),(32245,3,6),(32020,3,7),(32840,3,8),(32772,3,9),(33573,3,10),(33816,3,11),(31735,3,12),(0xd9634,3,13),(0x76139,3,33),(0x5a09e,3,44),(0x4f261,3,46),(16265,4,4),(32326,4,5),(32655,4,6),(33369,4,7),(32182,4,8),(32287,4,9),(33787,4,10),(32344,4,11),(33033,4,12),(16455,5,5),(32494,5,6),(33055,5,7),(32937,5,8),(32959,5,9),(32244,5,10),(32923,5,11),(32407,5,12),(16394,6,6),(32764,6,7),(32455,6,8),(32427,6,9),(33340,6,10),(31991,6,11),(32981,6,12),(0x225c28,6,35),(15616,7,7),(33180,7,8),(33117,7,9),(31812,7,10),(33338,7,11),(32242,7,12),(0x14a556,7,52),(16490,8,8),(32982,8,9),(32189,8,10),(32944,8,11),(32388,8,12),(16462,9,9),(32185,9,10),(32932,9,11),(32342,9,12),(16439,10,10),(32906,10,11),(33489,10,12),(16995,11,11),(0xdba7a,11,12),(0x477d7,11,17),(0x1de06,11,35),(0xc5de9,11,46),(0x675e5,11,51),(16570,12,12),(0x461e6,12,25),(57407,12,31),(0x579c7,12,33),(0xadacb,13,35),(0x2ebcf,13,44),(0x3b0c3,13,49),(1481,14,39),(3162,16,31),(0x2e820,16,36),(16870,16,50),(0x6a6d8,16,51),(0x27220,16,52),(2578,19,36),(48912,21,35),(25610,24,52),(0xc07dc,25,35),(0x104d83,25,46),(0x6771a,25,51),(0x973b5,26,36),(1099,26,39),(0x2f8d2,26,51),(0x4d2bc,28,36),(0x2a284,30,35),(0x88218,30,36),(44387,30,52),(0xf993f,31,35),(13122,32,44),(0xeeb8c,32,46),(79919,32,47),(0x23c3c,32,49),(0xe4861,33,35),(0x1ac6a3,33,36),(16888,33,44),(0x2847f,33,46),(0x276d21,35,35),(26114,35,40),(0x1a39b0,35,44),(0x936a9,35,47),(0xbb425,35,48),(10569,36,41),(0x88369,36,44),(0x671e0,36,45),(0x14a882,36,46),(0xa1d58,36,49),(0x6b0e1,36,52),(16005,39,49),(445,39,52),(0x348c3,44,50),(0x54ed0,44,51),(0x32bfc,45,46),(0x4d231,46,46),(0x1c3541,46,51),(0xe49ee,49,50),(0x6335a,50,52),(0x14a3ee,51,52),(0x26904,52,52)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(661,![2,10,32,-23,-32,18,-12,21,21,21,-40,-2,-18]),(366,![15,20,2,40,-2,-5,12,18,-6,-6,-27,4,23]),(1867,![2,-12,-23,4,-26,-2,-10,40,-4,-4,18,-16,-2]),(465,![17,14,10,-29,0,-7,14,-3,-8,-8,3,-40,25])]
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
theorem conclusion : AffineWireTree.Solves t10819 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10819

namespace W113Vega13.C00.N10821
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10821
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10821.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 6 → CachedRows.Data := ![⟨2,0x18b02,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013302]⟩,⟨2,0x32e65,0x1001010111002,[.raw 2 0x1f7757f 6 0x12d02012f02]⟩,⟨2,0x52bb9,0x12011000011,[.raw 2 0x3df5ff5 10 0x13202012e020b020206]⟩,⟨2,0x1d15c,0x110201000011,[.raw 2 0x35fdff5 22 0x13302012a01290128012701261421141a461801af11]⟩,⟨2,0x2a611,0x112011000011,[.raw 2 0x35f5ff5 8 0x13002012e020204]⟩,⟨2,58803,0x1001210111000,[.raw 2 0x1f7757f 8 0x12e020704012f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10821.length) := [(5583,0,0),(11264,0,1),(12060,0,2),(9788,0,3),(10111,0,4),(10401,0,5),(11769,0,6),(10308,0,7),(10405,0,8),(10274,0,9),(10773,0,10),(10611,0,11),(10757,0,12),(5645,1,1),(11317,1,2),(10279,1,3),(10282,1,4),(10270,1,5),(11159,1,6),(10831,1,7),(10282,1,8),(10216,1,9),(11096,1,10),(0x8cf30,1,11),(10513,1,12),(64624,1,45),(0x9a5bf,1,51),(6002,2,2),(9896,2,3),(9110,2,4),(10466,2,5),(10468,2,6),(11490,2,7),(10470,2,8),(10371,2,9),(10548,2,10),(0x27ab8a,2,11),(10639,2,12),(0x51f123,2,36),(0x429f7f,2,52),(5972,3,3),(11968,3,4),(10655,3,5),(10731,3,6),(10474,3,7),(10618,3,8),(10411,3,9),(11090,3,10),(10238,3,11),(10783,3,12),(0x16a303,3,35),(0x7ad04,3,46),(5903,4,4),(10589,4,5),(9916,4,6),(11210,4,7),(10580,4,8),(10506,4,9),(11474,4,10),(10484,4,11),(10351,4,12),(0x75c6ea,4,35),(0x4d8235,4,51),(5573,5,5),(10276,5,6),(10441,5,7),(11113,5,8),(11293,5,9),(9894,5,10),(10875,5,11),(10941,5,12),(4871,6,6),(12075,6,7),(10293,6,8),(10297,6,9),(11352,6,10),(10539,6,11),(10176,6,12),(0x69e7d,6,35),(4954,7,7),(10452,7,8),(10147,7,9),(11123,7,10),(10337,7,11),(10780,7,12),(0x57a2f0,7,34),(5561,8,8),(11303,8,9),(9917,8,10),(10899,8,11),(10951,8,12),(5816,9,9),(9545,9,10),(11307,9,11),(11024,9,12),(6209,10,10),(10111,10,11),(10115,10,12),(0x19ed3c,11,11),(0x38332e,11,12),(0x68e43,11,26),(0x159114,11,46),(5431,12,12),(35541,12,17),(0x2b3e5,12,30),(0xc49d9,12,31),(0xd0026,12,32),(0x20692c,12,35),(41800,13,31),(24984,13,49),(0x66f7b,13,50),(0x3d5b3,13,51),(54020,14,14),(35038,14,24),(0x5e861,14,34),(0x55461,14,36),(63164,14,49),(0x143db0,14,52),(3039,15,16),(80004,15,31),(35408,15,35),(1082,15,39),(0x535dc,15,44),(0x314dd,15,50),(0x24f0e,15,52),(0x35cea,16,45),(0x4eb83,17,46),(0xd0f4e,19,35),(0x4da8b,20,35),(0x7be97,23,35),(0x1ac26,24,24),(0x88e30,24,46),(0x1a7e8,25,35),(25557,26,32),(51236,29,51),(0x32736,31,46),(0x12628b,32,35),(79961,32,44),(0x5ac29,32,49),(96925,32,51),(0x2d890,32,52),(20097,33,35),(0xa8ea5,33,36),(56847,33,51),(0x81ef7,33,52),(25034,34,38),(16517,34,39),(0xb893b,34,50),(0x1ef9f6,34,52),(0x44dd98,35,44),(0xf2105,35,46),(0x38678d,36,44),(0x3cdf5b,36,46),(10557,38,44),(71589,44,45),(0x1877ff,44,50),(0xd0308,44,52),(0x3560c,45,46),(0x3fc27,45,52),(0x53f5c1,46,52),(0xe0973,49,50),(0x4c6e6,49,51),(0x29ccf,49,52),(0xe4bb4,51,51)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1327,![0,16,-1,40,11,-12,3,-3,-12,-17,0,4,7]),(54370,![0,3,3,-1,-1,1,0,-2,1,0,-4,1,0]),(98122,![1,-1,-2,-1,4,0,3,-4,0,1,-2,1,-1]),(451,![10,0,19,-24,-32,14,-7,-10,14,23,-40,17,12]),(45063,![4,0,1,4,2,-1,0,-2,-1,-2,-2,2,1]),(801,![21,2,-19,8,-18,-1,-40,35,-1,3,3,0,-9]),(405,![3,13,-18,-16,2,-7,6,-5,-7,4,10,40,-13]),(325,![32,25,40,-22,-26,-17,20,13,-17,-25,20,-12,-8])]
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
theorem conclusion : AffineWireTree.Solves t10821 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10821

namespace W113Vega13.C00.N10823
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10823
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10823.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x389b5d83d,0x1001010110002,[.raw 2 0x1f775ff 23 0x1350205340a3305310221021f021a0211020e14031413]⟩,⟨2,0x4adcee12,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013302]⟩,⟨2,0x243279fbf,0x112011000011,[.raw 2 0x35f5ff5 8 0x13002012e020204]⟩,⟨2,0x1a0969afe,0x110201000011,[.raw 2 0x35fdff5 22 0x13302012a01290128012701261421141a461801af11]⟩,⟨2,0x1e1f010d,0x110101001112,[.raw 2 0x35ddf57 23 0x5340a3305310221021f021a0211020e14031413013502]⟩,⟨2,0x12084a093,0x1002100111100,[.raw 2 0x1fdf55f 8 0x12e020204013002]⟩,⟨2,0xe3acd3d3,0x110211000111,[.raw 2 0x35f5fd5 8 0x12f020704012e02]⟩,⟨2,0x248dba5,0x1021011000011,[.raw 2 0x1f75ff5 8 0x12b020134020404]⟩,⟨2,0xd35e9fcc,0x1001210111000,[.raw 2 0x1f7757f 8 0x12e020704012f02]⟩,⟨2,0x17c4ca5c9,0x120100111100,[.raw 2 0x37df55f 8 0x134020404012b02]⟩,⟨2,0x101cbd4e0,0x1021011010011,[.raw 2 0x1f75df5 17 0x531052c022002190218040d0a0d013402]⟩,⟨2,0xe54b27e3,0x110101201100,[.raw 2 0x35ddf5f 10 0x1340206040135020104]⟩,⟨2,0x9bf3baf9,0x120100101100,[.raw 2 0x37df75f 17 0x134020531052c022002190218040d0a0d]⟩,⟨2,0x154982d67,0x110100201100,[.raw 2 0x35dff5f 22 0x13402012a01290128012701261421141a461901af11]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10823.length) := [(0x3bd0b2e06,1,14),(0x29c0a7dfc,2,3),(0x20d21e940,2,25),(0xcfca7aab8,3,4),(0x236fd42668,3,12),(0x9c9eb0f0,3,14),(0x32fd4f350,3,15),(0x19205770ea,4,35),(0xd4f89808,6,14),(0x33f7396e,6,17),(0x78ddb0364,6,24),(0x81ea0f93,6,49),(0x6291a21ea,7,35),(0x1c61263ccf,7,44),(0x83adc0342,7,49),(0x50b40d890,7,50),(0x51f4e3d6a4,7,52),(0x6e62e8082,11,33),(0x7268b9a5c,12,26),(0x2048056a0,12,31),(0x2048056a0,12,33),(0x1278a25d4,13,14),(0xd708317a,13,31),(0x508fb2860,13,45),(0x88962f3db,13,51),(0xfd76266,14,14),(0x674cde20,14,16),(0xdce228d2,14,30),(0x2048056a0,15,35),(0xbd5c308a,17,24),(0x13d462bc6,17,25),(0x1975ccb78,17,33),(0x1f34b7026,24,24),(0xf976631c,24,25),(0x3e73ed0ba,24,35),(0x40900ad40,24,36),(0x41bd04dd,24,39),(0x4aa592dbb,24,46),(0x1d9667959,24,49),(0x66b757995,24,53),(0x1165d1bdc,25,25),(0x20251f96,25,26),(0xcae33544,25,29),(0x7a8010c70,25,46),(0x3192f6d6f,25,50),(0x1df6d5a0,26,26),(0x302434ad6,26,36),(0x2b6955476,31,44),(0x4b6e9e877,31,49),(0x19d0cc2ec,32,35),(0x72bc31f4f,32,46),(0x748fc0c02,32,51),(0x3ae4433fe,32,52),(0x2448273de,33,33),(0x61b679e79,33,46),(0x9ed684ee8,35,35)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x18c089bf6,![2,2,0,-1,-1,4,-2,2,0,-3,-3,-3,-3]),(0xa4c4aeb0,![2,2,0,2,-3,-4,-3,4,1,1,0,0,1])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 4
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
theorem conclusion : AffineWireTree.Solves t10823 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10823

namespace W113Vega13.C00.N10825
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10825
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10825.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x1f361a09537a94ed8444,0x12011000011,[.raw 2 0x3df5ff5 10 0x13202012e020b020206]⟩,⟨2,0xe271bc2957897941598,0x112011000011,[.raw 2 0x35f5ff5 8 0x13002012e020204]⟩,⟨2,0x8cb38a4b051cab49dbc,0x1120100111100,[.raw 2 0x17df55f 10 0x134020c020406013202]⟩,⟨2,0x5799850a43c1b78aa10,0x1001010112001,[.raw 2 0x1f775fd 6 0x12d02013502]⟩,⟨2,0x985ac383be5f14810c6,0x1001010111102,[.raw 2 0x1f7755f 8 0x12d020204013302]⟩,⟨2,0x25564643210bcc237910,0x110201000011,[.raw 2 0x35fdff5 22 0x13302012a01290128012701261421141a461801af11]⟩,⟨2,0x32d093cbd808c3a64008,0x110101000012,[.raw 2 0x35ddff7 8 0x13302012d020204]⟩,⟨2,0x1b98eb8ca6b5fd0e1eb6,0x120100111100,[.raw 2 0x37df55f 8 0x134020404012b02]⟩,⟨2,0x288ce6bca86236350702,0x1021011000011,[.raw 2 0x1f75ff5 8 0x12b020134020404]⟩,⟨2,0xb35d5e1e1170bd83f0,0x110201000111,[.raw 2 0x35fdfd5 8 0x12f02012e020704]⟩,⟨2,0xe8e6a93fcf8d7ec492,0x1001010111002,[.raw 2 0x1f7757f 6 0x12d02012f02]⟩,⟨2,0xb3b763e13363ddfa030,0x1001210111000,[.raw 2 0x1f7757f 8 0x12e020704012f02]⟩,⟨2,0x252bacbc262a5fb9d854,0x1001011210011,[.raw 2 0x1f75df5 22 0x12a01290128012701261421141a461901af11013402]⟩,⟨2,0xa4e84934a063110cdd0,0x110011002111,[.raw 2 0x35f5fd5 8 0x136020604012e02]⟩,⟨2,0x1f1893b1f1a0cbbec802,0x1002100111100,[.raw 2 0x1fdf55f 8 0x12e020204013002]⟩,⟨2,0x15b27938e9fe4c1068a6,0x120100101100,[.raw 2 0x37df75f 17 0x134020531052c022002190218040d0a0d]⟩,⟨2,0x52137fb9ea64bbba4f38,0x110100201100,[.raw 2 0x35dff5f 22 0x13402012a01290128012701261421141a461901af11]⟩,⟨2,0x52ee93f7ab91c347d722,0x110010002111,[.raw 2 0x35f7fd5 8 0x13602012e020604]⟩,⟨2,0x35ca96f3a25b933baf8,0x1101210111000,[.raw 2 0x177757f 10 0x12e020b020706013102]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10825.length) := [(0x1e793345e34818df77ae,2,39),(0x1fd6e2cc9fe5a65261c,4,40),(0x3a6b240d77a7eee63144,13,14),(0x33cab398142814344a64,13,17),(0x1ec22dd1e278f94dc83c,13,18),(0x260699201e797957788,13,40),(0x38eaf8d848bd6ca7af00,13,44),(0x9e5aedefdb1ff52cd04,14,14),(0xf33fae4214b8dd62718,14,29),(0x11ab891f78a9fe4384,14,38),(0x1892d89f2145e200366,14,39),(0x1a0c0b9b08acc83f4360,14,44),(0x941a438ecdf6078ce2d0,14,53),(0x123a238f3ed3b2734eac,15,15),(0x1daec84704180c8af08,15,32),(0xafbd7a71eadc1ca66c,15,33),(0x1fedfadd22dbd659f8e8,16,54),(0x2672f703728c032c9b48,17,17),(0x2b8748680c2b13c7588c,17,25),(0x1b076631886f0d74fc20,17,26),(0x7c0487e0b7fe13d9f500,17,35),(0x3e6771a33e0a50431ed2,17,53),(0x366e9782526347bb8a8,18,25),(0x11d63e63a35eb52c3df0,19,32),(0x6ee8bbeefc3c3a1fb09c,20,36),(0x80d3a6a90fdf48b093e4,22,36),(0x13149a451f935383358f0,22,54),(0x40b18814ac09e74bd08,24,30),(0x6ab2eef697eccbed6e6,24,38),(0x318779e924a171f0d82,24,39),(0x23f4d39f77b211dd1a4,24,41),(0x2ac9e53c0861f891458,24,42),(0x768e6412a07dc416e3fc,25,26),(0x8943f62e48cf33024f8,25,28),(0x77f2c0ea56f4ea2f6c,25,39),(0x85d411a4f9a4f2b47c1e,25,46),(0x107da660bf0b2e2257dfa,25,49),(0xc2f30bd91f24b1f0f90c,25,50),(0x605b3e203dea3de009a,26,53),(0x1cb148f4376a17b1ee,26,54),(0x46b9a6e9b4d238419d4e,27,52),(0x3828c8c891e327690bfc,28,36),(0x42e7e3e0cb1b2b317648,29,36),(0xbcb97fd2fdac0e8e6f76,29,51),(0x5269847081343c99b04,30,32),(0x7c0042e9eb3f0f59064,31,32),(0x701666f72fcbf31c80a8,31,46),(0x4b9cdf031cb89ac8b66e,31,49),(0x4909906fa0fbb77b55b0,32,32),(0x194435528035665c9d78,32,33),(0x1357c84887e0ad36690,32,41),(0x11852b9a8ebb403ea8a0,33,33),(0x514ed5b526f596ee5b0,33,36),(0xf46bfbc83edd0b0683de,33,54),(0xcefe36ba2a0abf11456,35,39),(0x3c60870480b6cdaec310,38,46),(0x10c13bee80f3c8b2ce40,38,49),(0x1af3d749d357778ea61c,38,50),(0xd4ef4872e1ecc1d9ea8,38,52),(0xd619ffa2837bc1fb86c,38,54),(0x9fd06ee713d05b4e8e9,39,49),(0x3a6658b18281250716,39,53),(0x1393a25bd57a68f6957,39,54),(0x28265cfa09b8c974df2,40,45),(0x1d2eb54789365a180da,40,46),(0x3bf7b91516f30e165d4,40,49),(0x470ca5a5c70c4444e4c,41,49),(0x8b047dc6354377ff5c8,41,51),(0x2b1605e28808ca3a4b,41,52),(0x1c2455d224677e048310,41,54),(0x124ad9b6a2ab674abe4,42,50),(0xae27dbb8c3d325677b,42,54),(0x95d5bd9f079131c22ad0,50,50)]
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
theorem conclusion : AffineWireTree.Solves t10825 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10825

namespace W113Vega13.C00.N10827
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10827
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10827.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x27ed79e67a,0x21011000011,[.raw 2 0x3f75ff5 10 0x132020134020c020406]⟩,⟨2,0xd9a2489c4,0x110101002110,[.raw 2 0x35ddfd7 6 0x13502012d02]⟩,⟨2,0x210e52b65e,0x1001010112001,[.raw 2 0x1f775fd 6 0x12d02013502]⟩,⟨2,0x3a11b6ae24,0x12011000011,[.raw 2 0x3df5ff5 10 0x13202012e020b020206]⟩,⟨2,0x54cda18b5c,0x112011000011,[.raw 2 0x35f5ff5 8 0x13002012e020204]⟩,⟨2,0x151c5a786c,0x1002100111100,[.raw 2 0x1fdf55f 8 0x12e020204013002]⟩,⟨2,0x1fb859bafe,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013302]⟩,⟨2,0x3478c515a,0x1120100111100,[.raw 2 0x17df55f 10 0x134020c020406013202]⟩,⟨2,0x83114c89aa,0x110201000011,[.raw 2 0x35fdff5 22 0x13302012a01290128012701261421141a461801af11]⟩,⟨2,0x14286e6246,0x110101000012,[.raw 2 0x35ddff7 8 0x13302012d020204]⟩,⟨2,0x19baf0e51a,0x110201000111,[.raw 2 0x35fdfd5 8 0x12f02012e020704]⟩,⟨2,0x285c3bcd44,0x1001210111000,[.raw 2 0x1f7757f 8 0x12e020704012f02]⟩,⟨2,0x1d4bcb762c,0x1021011000011,[.raw 2 0x1f75ff5 8 0x12b020134020404]⟩,⟨2,0x2ee4f05eac,0x1001010111002,[.raw 2 0x1f7757f 6 0x12d02012f02]⟩,⟨2,0x45bf832fc0,0x120100111100,[.raw 2 0x37df55f 8 0x134020404012b02]⟩,⟨2,0xa125fee4aa,0x110100201100,[.raw 2 0x35dff5f 22 0x13402012a01290128012701261421141a461901af11]⟩,⟨2,0x2c80a6bfea,0x110012001111,[.raw 2 0x35f7f55 6 0x13702013602]⟩,⟨2,0x252d44eea6,0x1001011210011,[.raw 2 0x1f75df5 22 0x12a01290128012701261421141a461901af11013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10827.length) := [(0x2eb23f7955c,2,51),(0x99aee13636,4,51),(0x226089f2a2e,6,46),(0x87dcbcbe66a,7,52),(0x1621738cdc,11,13),(0x8edf3a63e4,11,14),(0xb72aae524,11,26),(0x10fb330ce38,11,29),(0x11e05f0ed20,11,33),(0x117a22fe65c,12,33),(0x395e5efc7ce,12,53),(0x59e107c098,12,55),(0xd0efc803fa,13,44),(0xb9e258a93e,13,45),(0x8225939a52,13,51),(0x5318c73bfa,13,55),(0x1b181b0434,14,14),(0x6eb8bcfa8,14,24),(0x1bfa77e5b4,14,27),(0x6fa51923b8,14,44),(0x3c8c7b57aa,14,48),(0x24df58148,14,53),(0x554f30d154,15,36),(0x1d20bea66c,15,44),(0x188690a6b4c,15,52),(0x24e1250b60,15,55),(0xb7946327f6,16,55),(0x260c617e00,17,17),(0x6adb38dbd8,17,25),(0x126d4d15a0,17,33),(0x28357bf1c6,17,49),(0x5f14554c68,22,36),(0xa82413d8c4,24,24),(0x2fbfbc58d8,24,36),(0x49f6d4c72,24,39),(0xfffcb97d80,24,43),(0x2062cc9610,24,50),(0x532169ac18,25,25),(0x887f8c23c4,25,26),(0x575054e848,25,35),(0x1725f4d9806,25,46),(0x18a093118e0,25,49),(0xadd7de21d4,25,51),(0x4402b6b0d4,25,53),(0x10850bfd3e0,26,55),(0x7c1b25de00,29,36),(0xa7ba00e328,29,51),(0x7af02736b4,31,35),(0x13acda8910,32,32),(0xa296741190,32,33),(0x718504bb94,32,35),(0x54e91b77c,32,36),(0xde12f4b0fa,32,46),(0x12b4c7a1e8,32,51),(0xf4bfd6f6,32,52),(0x10453010222,33,51),(0x6abf2f52c2,33,55),(0x33a6613cf2e,35,53),(0xa08b278284,35,55),(0x50bc077a418,36,44),(0x5b7fdbf8a0,36,45),(0xe6e4f01c4,38,44),(0x19fbd198283,44,55),(0x209166542c8,45,45),(0x7c46dabdc2,45,51),(0xb82c1f2513,46,55),(0x1c30c1d1df4,49,51),(0x176324ccd37,49,55),(0x24c95c009b1,50,50),(0x2533359764d,50,52),(0x3e236d5ee1,53,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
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
theorem conclusion : AffineWireTree.Solves t10827 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10827

namespace W113Vega13.C00.N10829
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10829
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10829.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 27 → CachedRows.Data := ![⟨2,0x4d342bad9a6a,0x1002100111100,[.raw 2 0x1fdf55f 8 0x12e020204013002]⟩,⟨2,0xe078c947ec68,0x1000120111100,[.raw 2 0x1fdf55f 6 0x13802013002]⟩,⟨2,0xfa8879ccf3a,0x1000210111100,[.raw 2 0x1ff755f 29 0x13802193714350f3419330f320f30052c061d061b061a0812040e3c19]⟩,⟨2,0x34e893e88f90,0x21011000011,[.raw 2 0x3f75ff5 23 0x132020f370a34052c142308210211080f020e140c1e13]⟩,⟨2,0x3c2e65439b8c,0x12011000011,[.raw 2 0x3df5ff5 23 0x132020f370a34052c0421041a04180611020e280b1e13]⟩,⟨2,0x7005dd5e9c3a,0x112011000011,[.raw 2 0x35f5ff5 8 0x13002012e020204]⟩,⟨2,0x57c94d1aa55e,0x1001010111102,[.raw 2 0x1f7755f 8 0x12d020204013302]⟩,⟨2,0xb3bf064bc778,0x1001010112001,[.raw 2 0x1f775fd 6 0x12d02013502]⟩,⟨2,0xdeeeb8fafd4,0x111021000011,[.raw 2 0x357dff5 6 0x13002013802]⟩,⟨2,0x48dc3cd815d0,0x1001010111002,[.raw 2 0x1f7757f 6 0x12d02012f02]⟩,⟨2,0x2b2d452fd2fa,0x110101002110,[.raw 2 0x35ddfd7 6 0x13502012d02]⟩,⟨2,0x5cf2ec4c0060,0x12011000111,[.raw 2 0x3df5fd5 10 0x132020204012e020b04]⟩,⟨2,0x13ca70787cb4,0x1101010111002,[.raw 2 0x177757f 8 0x12d020b04013102]⟩,⟨2,0x39724fad29b8,0x1001200111000,[.raw 2 0x1f7f57f 10 0x12e0201380130012f06]⟩,⟨2,0xdeb00be77862,0x1001210111000,[.raw 2 0x1f7757f 10 0x1380130012e06012f02]⟩,⟨2,0xaeb42aada4dc,0x120100111100,[.raw 2 0x37df55f 8 0x134020404012b02]⟩,⟨2,0xde2624ed8962,0x1021011000011,[.raw 2 0x1f75ff5 8 0x12b020134020404]⟩,⟨2,0x164fa4611d162,0x110201000011,[.raw 2 0x35fdff5 22 0x13302012a01290128012701261421141a461801af11]⟩,⟨2,0x9f105dd8495a,0x110201001110,[.raw 2 0x35fdf57 14 0x13502013801370130012f012d0a]⟩,⟨2,0x255ad6ff3a24,0x110201001011,[.raw 2 0x35fdf75 16 0x1350133012d06013801370130020208]⟩,⟨2,0x5b0dae2463a4,0x110211001111,[.raw 2 0x35f5f55 22 0x12a01290128012701261421461f141a01af11013702]⟩,⟨2,0x222a493ac27e,0x10211001111,[.raw 2 0x3df5f55 30 0x3c3805353c323c311e2c01270a210c20241f0c1a0c170196170137020b04]⟩,⟨2,0xba0f6cbd46e,0x10201001111,[.raw 2 0x3dfdf55 16 0x1350131012d06013801370130020b08]⟩,⟨2,0x953b7cbb0d66,0x120100101100,[.raw 2 0x37df75f 17 0x134020531052c022002190218040d0a0d]⟩,⟨2,0xd2c0e27c19d0,0x110100201100,[.raw 2 0x35dff5f 22 0x13402012a01290128012701261421141a461901af11]⟩,⟨2,0x7d875b64558,0x1120100101100,[.raw 2 0x17df75f 10 0x134020c040132020404]⟩,⟨2,0x1d34f15c2ff0,0x21011010011,[.raw 2 0x3f75df5 10 0x1320204040134020c04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10829.length) := [(0x86330a654500,4,18),(0x10c77fbb57e64,6,26),(0x316210d711050,11,14),(0x765b62ff3ca8,13,33),(0x174d7b48320dc,13,44),(0x5a63a9c84ed9c,13,45),(0x7785d1b4c0dd6,13,53),(0xacc5fad08d54,14,14),(0x2a34f30626ec,14,29),(0x24806acb83d08,14,44),(0x210ed13844b54,14,52),(0x57811b74ebec,14,55),(0x12f0a95cf1d8,16,32),(0x1fdc097a49aa0,16,35),(0x2dcb400696ec,17,17),(0x177b684f19cb4,17,25),(0x21fa07aad2e24,17,55),(0x14a0018eb3e68,20,56),(0x189cd34964178,22,35),(0x5583fb6308b0,23,24),(0x1559311e576f0,24,24),(0xa3034efe5718,24,31),(0x3800b5698cc,24,39),(0x23343975bd96a,24,52),(0x13bc96ef686e,24,54),(0x26c647f81f5e,24,55),(0x5883ed2f3374,24,56),(0x12a504a4b8cee,25,46),(0x29c8d028c343e,25,49),(0xd7e259ef1ee2,25,53),(0x1607ea37f83ec,25,55),(0x6d5882b5c594,26,31),(0x3a7ba19620fc4,26,35),(0x66190a1046a84,30,35),(0x6105af0fcca72,31,52),(0x579148d6c9ec,31,55),(0x1a512b766bdde,31,56),(0x1ad702144100,32,32),(0xe27633fa1484,32,33),(0x222b71725493a,32,46),(0x3daaae739de90,32,52),(0x573da15fc7ba6,32,55),(0x152aa4a8ab22,32,56),(0x10d4593c8fe28,33,33),(0xc20210e2b9ea8,33,35),(0xc8183bd0a20ac,33,36),(0x7e48d902a9cc,33,45),(0x26bab7e929c5c,33,51),(0x312bdee76e14,35,39),(0x38df80a7f718,39,56),(0x544459436123,40,45),(0x47a422dad4d8,42,50),(0x8f951cdfbc27a,44,56),(0x2518e98c5d4fe,45,45),(0x6518f800394a1,48,51),(0x608e21757302f,48,52),(0x16d3775aabbbf,48,55),(0x133accaf012e2,49,50),(0x5283d6069dae1,50,50),(0x298dfa2a92db6,50,52),(0xca7127e353a24,52,56),(0x81a9af43e4e0d,53,53)]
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
theorem conclusion : AffineWireTree.Solves t10829 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10829

namespace W113Vega13.C00.N10831
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10831
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10831.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x15b04cf26078,0x110101002110,[.raw 2 0x35ddfd7 6 0x13502012d02]⟩,⟨2,0x2c302aed5530,0x1001010112001,[.raw 2 0x1f775fd 6 0x12d02013502]⟩,⟨2,0x48b4029860ac,0x1001010111002,[.raw 2 0x1f7757f 6 0x12d02012f02]⟩,⟨2,0x5e8044a90a6c,0x1002100111100,[.raw 2 0x1fdf55f 23 0x5390538053705340531052e041a041802111413013002]⟩,⟨2,0x13a8460a72b0,0x1002110111100,[.raw 2 0x1fd755f 22 0x12a01290128012701261421141a461801af11013802]⟩,⟨2,0x90ddb6a2fdc,0x1020110111100,[.raw 2 0x1fd755f 17 0x531052c022002190218040f0a0d013802]⟩,⟨2,0x18411cb04e8,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013302]⟩,⟨2,0xb28d8988884e,0x110201000011,[.raw 2 0x35fdff5 22 0x13302012a01290128012701261421141a461801af11]⟩,⟨2,0x83aaba5ad44,0x120100101100,[.raw 2 0x37df75f 17 0x134020531052c022002190218040d0a0d]⟩,⟨2,0x406dd4491e2c,0x110100201100,[.raw 2 0x35dff5f 22 0x13402012a01290128012701261421141a461901af11]⟩,⟨2,0x644caa054824,0x1021011000011,[.raw 2 0x1f75ff5 8 0x12b020134020404]⟩,⟨2,0x237a2d5f12f4,0x1021011010011,[.raw 2 0x1f75df5 17 0x531052c022002190218040d0a0d013402]⟩,⟨2,0x254abd96450,0x1001011210011,[.raw 2 0x1f75df5 22 0x12a01290128012701261421141a461901af11013402]⟩,⟨2,0x3eb157015d6a,0x120100111100,[.raw 2 0x37df55f 8 0x134020404012b02]⟩,⟨2,0x218115694f0,0x1002100111000,[.raw 2 0x1fdf57f 8 0x12e020130020204]⟩,⟨2,0x651e0b758bc,0x1001200111000,[.raw 2 0x1f7f57f 8 0x12e02012f020704]⟩,⟨2,0x9e5db96e334,0x12011000111,[.raw 2 0x3df5fd5 10 0x132020204012e020b04]⟩,⟨2,0x1e9d7e61c116,0x110201000111,[.raw 2 0x35fdfd5 8 0x12f02012e020704]⟩,⟨2,0x20c102d2d89a,0x110211000111,[.raw 2 0x35f5fd5 8 0x12f020704012e02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10831.length) := [(0x5a6d5dc91d30,3,25),(0x33416bed0bba8,3,57),(0x1f593934099d0,6,24),(0x9bcdb235dd8,7,16),(0x17a790b52440,7,39),(0x72f8064960e4,7,50),(0x89ff7620c1744,7,52),(0x12201ec848a08,11,13),(0x375e2c9d3340,11,32),(0x1759a11a6b2d4,11,33),(0x575c6340f30,13,13),(0xeca2a1e9d514,13,45),(0x87846fda8ba0,13,51),(0xeab175de802,13,56),(0x58c1ebbc5876,13,57),(0x690721da63fc,14,14),(0x4c7bcf5f674c,14,44),(0x7e9dd2633618,14,51),(0x11617d4c59ab0,14,55),(0x3cea9ffb0330,14,56),(0x3163325e3dc8,15,31),(0x13aedc533e48,16,31),(0xcd7222a1c720,16,35),(0x7212628a0a4,17,17),(0x1268f4255b98,17,24),(0x1bf4f739dcbc,18,25),(0x5f0111ff29b8,24,24),(0x26bc0f67da2,24,39),(0x72801feb28ca,24,54),(0x626ee2e28798,25,25),(0xb0b6872e8f4,25,26),(0x32dc7ef24858,25,33),(0x1184910809dc4,25,46),(0x380cdee95b06,25,49),(0xb255eacc8a2e,25,53),(0x27334bb1b0034,25,56),(0x27a0e39be784,26,31),(0x357b2c655b008,26,35),(0x1c37fe00150fc,26,36),(0x134cf1a41252,26,53),(0x18383b42092fe,26,57),(0x29b96b85b88,29,32),(0xcf2773daa614,30,35),(0x15891b195d890,31,35),(0x8c2951203b7a,31,49),(0xe74e07d05c4,31,50),(0xabfb2bd8e6d0,32,32),(0x97c380a55362,32,45),(0xbf53bf9f4886,32,46),(0xf4520fa265c4,32,51),(0xe98cea2c7d4,32,52),(0x15aca2a1518e6,32,55),(0xd8f9699da44,32,56),(0xfc631151510,33,33),(0x1095c40a04b90,33,35),(0x2546bd7500f2,33,45),(0x250cf3faa418a,33,51),(0x7079d69b5bac,35,44),(0x2f18cc3cd09e4,35,53),(0x4fcd6d5ba06,40,45),(0x23fe073bf46,42,50),(0x9e5414c05812,44,57),(0x1d4c82a037ce9,45,45),(0x797a94c9e928,45,55),(0xed0f82b4e798,46,57),(0x1a56d5c6f13d,48,48),(0x9e7d27e7d162,48,51),(0x4f2a0a602c09,50,50),(0xe5fcb589b735,53,53),(0x2285a1896a8d8,53,57),(0x7ac568838f8,57,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 72
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t10831 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10831

namespace W113Vega13.C00.N10832
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10832
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10832.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0xdd8dd25,0x1021011000011,[.raw 2 0x1f75ff5 8 0x12b020134020404]⟩,⟨2,0x6d1a1f4,0x1001010110021,[.raw 2 0x1f775fd 19 0x53905370533041a0219020f020d0f0f013502]⟩,⟨2,0xdd9f1e,0x110201000111,[.raw 2 0x35fdfd5 8 0x12f02012e020704]⟩,⟨2,0x4b97a3d,0x1002100111100,[.raw 2 0x1fdf55f 8 0x12e020204013002]⟩,⟨2,0x27a7a00,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013302]⟩,⟨2,0x24a029b,0x1001210110000,[.raw 2 0x1f775ff 25 0x13702070405380535053405310221041f021a02120a0c1413]⟩,⟨2,0x28f21bd,0x1001210111000,[.raw 2 0x1f7757f 8 0x12e020704012f02]⟩,⟨2,0x44be7a8,0x2110111100,[.raw 2 0x3fd755f 17 0x53905300221022006180a0b0138020c04]⟩,⟨2,0x3c44541,0x1002100111000,[.raw 2 0x1fdf57f 17 0x12e0205390530022102200218040e0a0d]⟩,⟨2,0x5b7094,0x1001200110000,[.raw 2 0x1f7f5ff 22 0x13702012a01290128012701261421461f141a01af11]⟩,⟨2,0x2de170d,0x112001000011,[.raw 2 0x35fdff5 22 0x13802012a01290128012701261421141a461801af11]⟩,⟨2,0xd14e2a,0x1112001000011,[.raw 2 0x15fdff5 17 0x138020c04053905300221022006180a0b]⟩,⟨2,0x3130db6,0x1001010200011,[.raw 2 0x1f77ff5 24 0x139020c04012a012901280127012614214620141a01af11]⟩,⟨2,0x1e63c00,0x110211001111,[.raw 2 0x35f5f55 22 0x12a01290128012701261421461f141a01af11013702]⟩,⟨2,0x72f07b3,0x110101001120,[.raw 2 0x35ddf5f 19 0x13502053905370533041a0219020f020d0f0f]⟩,⟨2,0x1e63c00,0x120100111100,[.raw 2 0x37df55f 8 0x134020404012b02]⟩,⟨2,0xb4c15,0x110201000011,[.raw 2 0x35fdff5 22 0x13302012a01290128012701261421141a461801af11]⟩,⟨2,0x4a1e45f,0x110201001011,[.raw 2 0x35fdf75 23 0x133020304053905370a2402200418020e020d0a020a11]⟩,⟨2,0x37b1195,0x110101201100,[.raw 2 0x35ddf5f 21 0x134020604053905370533041a0219020f020d0f0f]⟩,⟨2,0x1a6bfc6,0x120100101100,[.raw 2 0x37df75f 17 0x134020531052c022002190218040d0a0d]⟩,⟨2,0x557f6f8,0x110100201100,[.raw 2 0x35dff5f 22 0x13402012a01290128012701261421141a461901af11]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10832.length) := [(0x3efe9c99,6,54),(0x2d6d5a1,7,52),(0x3c0e593e,12,13),(0x1f237976,12,24),(0x21c823a2,12,53),(0xa6a3c,13,13),(0x6e7a300,13,35),(0x16922235,13,45),(0x1fd39e5,13,53),(0x11977b81,13,56),(0x7888a82,14,14),(0x1352384,14,16),(0x317e118,14,25),(0xace6ecc,14,53),(0x1be43b06,14,57),(0x54513d0,15,31),(0x471e18,15,32),(0x3a405c42,15,35),(0x6c1a0ba,15,45),(0x5a5ccee,17,25),(0x80183e,17,33),(0x34c5fc2,18,33),(0x8950310,23,24),(0xb7878c4,24,24),(0x11bbd1ca,24,35),(0x23d8090,24,36),(0xa1f0b3,24,39),(0x11d9a8d,24,45),(0x16e082a4,24,52),(0x6c1a0ba,25,45),(0xe1e8053,25,49),(0x1e231f4a,25,55),(0x22b37e6a,25,56),(0x269f5a21,25,57),(0x6dd469e,26,26),(0x1d339182,26,35),(0x3f85f298,26,36),(0x3a1bdf2,29,32),(0xb8a787e,31,36),(0x90ee0c1,31,44),(0x704b3f,31,50),(0x71a20cd,31,51),(0x219c6eb0,31,52),(0x6c1a0ba,31,53),(0x7a98ee3,31,55),(0x1281a288,31,57),(0xe7a2a02,32,32),(0x2738f758,32,51),(0x7eb4afe,32,55),(0x212d4f9e,32,57),(0x4a49c50,33,33),(0x2160fa06,33,36),(0x544520f,33,45)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 53
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t10832 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10832

namespace W113Vega13.C00
open QuadraticCertificate FlatCases
theorem solve10832 : AffineWireTree.Solves t10832 goal := N10832.conclusion
theorem solve10831 : AffineWireTree.Solves t10831 goal := N10831.conclusion
theorem solve10830 : AffineWireTree.Solves t10830 goal := AffineWireTree.combine t10830 l10830 goal solve10831 solve10832
theorem solve10829 : AffineWireTree.Solves t10829 goal := N10829.conclusion
theorem solve10828 : AffineWireTree.Solves t10828 goal := AffineWireTree.combine t10828 l10828 goal solve10829 solve10830
theorem solve10827 : AffineWireTree.Solves t10827 goal := N10827.conclusion
theorem solve10826 : AffineWireTree.Solves t10826 goal := AffineWireTree.combine t10826 l10826 goal solve10827 solve10828
theorem solve10825 : AffineWireTree.Solves t10825 goal := N10825.conclusion
theorem solve10824 : AffineWireTree.Solves t10824 goal := AffineWireTree.combine t10824 l10824 goal solve10825 solve10826
theorem solve10823 : AffineWireTree.Solves t10823 goal := N10823.conclusion
theorem solve10822 : AffineWireTree.Solves t10822 goal := AffineWireTree.combine t10822 l10822 goal solve10823 solve10824
theorem solve10821 : AffineWireTree.Solves t10821 goal := N10821.conclusion
theorem solve10820 : AffineWireTree.Solves t10820 goal := AffineWireTree.combine t10820 l10820 goal solve10821 solve10822
theorem solve10819 : AffineWireTree.Solves t10819 goal := N10819.conclusion
theorem solve10818 : AffineWireTree.Solves t10818 goal := N10818.conclusion
theorem solve10817 : AffineWireTree.Solves t10817 goal := AffineWireTree.combine t10817 l10817 goal solve10818 solve10819
theorem solve10816 : AffineWireTree.Solves t10816 goal := AffineWireTree.combine t10816 l10816 goal solve10817 solve10820
theorem solve10815 : AffineWireTree.Solves t10815 goal := N10815.conclusion
theorem solve10814 : AffineWireTree.Solves t10814 goal := N10814.conclusion
theorem solve10813 : AffineWireTree.Solves t10813 goal := AffineWireTree.combine t10813 l10813 goal solve10814 solve10815
theorem solve10812 : AffineWireTree.Solves t10812 goal := N10812.conclusion
theorem solve10811 : AffineWireTree.Solves t10811 goal := AffineWireTree.combine t10811 l10811 goal solve10812 solve10813
theorem solve10810 : AffineWireTree.Solves t10810 goal := N10810.conclusion
theorem solve10809 : AffineWireTree.Solves t10809 goal := AffineWireTree.combine t10809 l10809 goal solve10810 solve10811
theorem solve10808 : AffineWireTree.Solves t10808 goal := N10808.conclusion
theorem solve10807 : AffineWireTree.Solves t10807 goal := AffineWireTree.combine t10807 l10807 goal solve10808 solve10809
theorem solve10806 : AffineWireTree.Solves t10806 goal := N10806.conclusion
theorem solve10805 : AffineWireTree.Solves t10805 goal := N10805.conclusion
theorem solve10804 : AffineWireTree.Solves t10804 goal := AffineWireTree.combine t10804 l10804 goal solve10805 solve10806
theorem solve10803 : AffineWireTree.Solves t10803 goal := N10803.conclusion
theorem solve10802 : AffineWireTree.Solves t10802 goal := AffineWireTree.combine t10802 l10802 goal solve10803 solve10804
theorem solve10801 : AffineWireTree.Solves t10801 goal := AffineWireTree.combine t10801 l10801 goal solve10802 solve10807
theorem solve10800 : AffineWireTree.Solves t10800 goal := N10800.conclusion
theorem solve10799 : AffineWireTree.Solves t10799 goal := N10799.conclusion
theorem solve10798 : AffineWireTree.Solves t10798 goal := AffineWireTree.combine t10798 l10798 goal solve10799 solve10800
theorem solve10797 : AffineWireTree.Solves t10797 goal := N10797.conclusion
theorem solve10796 : AffineWireTree.Solves t10796 goal := AffineWireTree.combine t10796 l10796 goal solve10797 solve10798
theorem solve10795 : AffineWireTree.Solves t10795 goal := N10795.conclusion
theorem solve10794 : AffineWireTree.Solves t10794 goal := AffineWireTree.combine t10794 l10794 goal solve10795 solve10796
theorem solve10793 : AffineWireTree.Solves t10793 goal := N10793.conclusion
theorem solve10792 : AffineWireTree.Solves t10792 goal := N10792.conclusion
theorem solve10791 : AffineWireTree.Solves t10791 goal := AffineWireTree.combine t10791 l10791 goal solve10792 solve10793
theorem solve10790 : AffineWireTree.Solves t10790 goal := N10790.conclusion
theorem solve10789 : AffineWireTree.Solves t10789 goal := N10789.conclusion
theorem solve10788 : AffineWireTree.Solves t10788 goal := AffineWireTree.combine t10788 l10788 goal solve10789 solve10790
theorem solve10787 : AffineWireTree.Solves t10787 goal := AffineWireTree.combine t10787 l10787 goal solve10788 solve10791
theorem solve10786 : AffineWireTree.Solves t10786 goal := N10786.conclusion
theorem solve10785 : AffineWireTree.Solves t10785 goal := AffineWireTree.combine t10785 l10785 goal solve10786 solve10787
theorem solve10784 : AffineWireTree.Solves t10784 goal := AffineWireTree.combine t10784 l10784 goal solve10785 solve10794
theorem solve10783 : AffineWireTree.Solves t10783 goal := AffineWireTree.combine t10783 l10783 goal solve10784 solve10801
theorem solve10782 : AffineWireTree.Solves t10782 goal := AffineWireTree.combine t10782 l10782 goal solve10783 solve10816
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

theorem solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1_H4_R1.H2 := by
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
    have v8832 : Valid t8832 x := by
      refine push_valid 38 t0 ⟨negLinear l0, true⟩ x v0 ?_
      change 0 < evalLinear (negLinear l0) x
      rw [evalLinear_neg, e0]
      exact neg_pos.mpr (hneg 2364 (by decide))
    have e8832 : evalLinear l8832 x = signedMass w 5771 := eval_mask w 5771 l8832 (by decide +kernel)
    have v8833 : Valid t8833 x := by
      refine push_valid 38 t8832 ⟨l8832, false⟩ x v8832 ?_
      change 0 ≤ evalLinear l8832 x
      rw [e8832]
      exact hpos 5771 (by decide)
    have e8833 : evalLinear l8833 x = signedMass w 4793 := eval_mask w 4793 l8833 (by decide +kernel)
    have v8834 : Valid t8834 x := by
      refine push_valid 38 t8833 ⟨l8833, false⟩ x v8833 ?_
      change 0 ≤ evalLinear l8833 x
      rw [e8833]
      exact hpos 4793 (by decide)
    have e8834 : evalLinear l8834 x = signedMass w 3271 := eval_mask w 3271 l8834 (by decide +kernel)
    have v10430 : Valid t10430 x := by
      refine push_valid 38 t8834 ⟨negLinear l8834, true⟩ x v8834 ?_
      change 0 < evalLinear (negLinear l8834) x
      rw [evalLinear_neg, e8834]
      exact neg_pos.mpr (hneg 3271 (by decide))
    have e10430 : evalLinear l10430 x = signedMass w 4792 := eval_mask w 4792 l10430 (by decide +kernel)
    have v10580 : Valid t10580 x := by
      refine push_valid 38 t10430 ⟨negLinear l10430, true⟩ x v10430 ?_
      change 0 < evalLinear (negLinear l10430) x
      rw [evalLinear_neg, e10430]
      exact neg_pos.mpr (hneg 4792 (by decide))
    have e10580 : evalLinear l10580 x = signedMass w 4412 := eval_mask w 4412 l10580 (by decide +kernel)
    have v10656 : Valid t10656 x := by
      refine push_valid 38 t10580 ⟨negLinear l10580, true⟩ x v10580 ?_
      change 0 < evalLinear (negLinear l10580) x
      rw [evalLinear_neg, e10580]
      exact neg_pos.mpr (hneg 4412 (by decide))
    have e10656 : evalLinear l10656 x = signedMass w 6840 := eval_mask w 6840 l10656 (by decide +kernel)
    have v10782 : Valid t10782 x := by
      refine push_valid 38 t10656 ⟨negLinear l10656, true⟩ x v10656 ?_
      change 0 < evalLinear (negLinear l10656) x
      rw [evalLinear_neg, e10656]
      exact neg_pos.mpr (hneg 6840 (by decide))
    exact solve10782 x (fun j => hw.nonneg _) (weights_mass w hw) v10782
  obtain ⟨s, h0, hm, he⟩ := hs
  refine ⟨s, h0, hm, ?_⟩
  rw [quadratic_eq_classical] at he
  exact he
end W113Vega13.PhysicalCase

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1_H4_R1.H2 := W113Vega13.PhysicalCase.solution
