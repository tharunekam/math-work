import OMAReductions.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H4_R1_H2_R1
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
def t2 := AffineClosure.positive t1 l1
def l2 : Linear 13 := ![-1,1,1,-1,-1,-1,-1,1,1,-1,1,1,-1]
def t306 := AffineClosure.negative t2 l2
def l306 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,1]
def t328 := AffineClosure.negative t306 l306
def l328 : Linear 13 := ![-1,1,1,1,-1,-1,1,1,1,-1,1,1,-1]
def t329 := AffineClosure.positive t328 l328
def l329 : Linear 13 := ![1,1,-1,-1,-1,-1,1,1,-1,-1,1,1,-1]
def t359 := AffineClosure.negative t329 l329
def l359 : Linear 13 := ![1,-1,1,1,-1,-1,1,-1,1,-1,1,1,-1]
def t360 := AffineClosure.positive t359 l359
def l360 : Linear 13 := ![1,-1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t361 := AffineClosure.positive t360 l360
def l361 : Linear 13 := ![1,1,-1,-1,-1,-1,-1,1,-1,1,1,1,1]
def t362 := AffineClosure.positive t361 l361
def l362 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,-1,1,1,1,-1]
def t363 := AffineClosure.positive t362 l362
def l363 : Linear 13 := ![1,1,-1,-1,1,-1,1,1,-1,1,-1,-1,1]
def t364 := AffineClosure.positive t363 l363
def l364 : Linear 13 := ![1,1,-1,-1,-1,-1,1,1,-1,1,1,-1,1]
def t365 := AffineClosure.positive t364 l364
def l365 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,1,-1,1,1]
def t366 := AffineClosure.positive t365 l365
def t367 := AffineClosure.negative t365 l365
def l367 : Linear 13 := ![1,-1,-1,-1,1,-1,1,1,-1,1,-1,-1,1]
def t368 := AffineClosure.positive t367 l367
def l368 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,1,-1,1,1,-1]
def t369 := AffineClosure.positive t368 l368
def t370 := AffineClosure.negative t368 l368
def l370 : Linear 13 := ![1,-1,-1,1,1,1,-1,-1,-1,1,-1,-1,1]
def t371 := AffineClosure.positive t370 l370
def t372 := AffineClosure.negative t370 l370
def l372 : Linear 13 := ![-1,1,1,1,-1,1,-1,1,-1,-1,1,-1,1]
def t373 := AffineClosure.positive t372 l372
def t374 := AffineClosure.negative t372 l372
def t375 := AffineClosure.negative t367 l367
def t376 := AffineClosure.negative t364 l364
def t377 := AffineClosure.negative t363 l363
def l377 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,-1,1,1,-1]
def t378 := AffineClosure.positive t377 l377
def t379 := AffineClosure.negative t377 l377
def t380 := AffineClosure.negative t362 l362
def l380 : Linear 13 := ![1,1,-1,-1,-1,-1,1,1,-1,1,1,-1,1]
def t381 := AffineClosure.positive t380 l380
def l381 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,1,-1,1,1,-1]
def t382 := AffineClosure.positive t381 l381
def l382 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,1,-1,1,1]
def t383 := AffineClosure.positive t382 l382
def l383 : Linear 13 := ![1,1,-1,-1,-1,-1,1,1,-1,1,1,-1,-1]
def t384 := AffineClosure.positive t383 l383
def t385 := AffineClosure.negative t383 l383
def t386 := AffineClosure.negative t382 l382
def l386 : Linear 13 := ![1,1,-1,-1,-1,-1,1,1,-1,1,1,-1,-1]
def t387 := AffineClosure.positive t386 l386
def t388 := AffineClosure.negative t386 l386
def l388 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,-1,1]
def t389 := AffineClosure.positive t388 l388
def t390 := AffineClosure.negative t388 l388
def l390 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,1,1,-1]
def t391 := AffineClosure.positive t390 l390
def t392 := AffineClosure.negative t390 l390
def t393 := AffineClosure.negative t381 l381
def l393 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,-1,1]
def t394 := AffineClosure.positive t393 l393
def t395 := AffineClosure.negative t393 l393
def l395 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,1,-1,1,1]
def t396 := AffineClosure.positive t395 l395
def l396 : Linear 13 := ![1,1,-1,-1,1,-1,1,1,-1,1,-1,-1,1]
def t397 := AffineClosure.positive t396 l396
def t398 := AffineClosure.negative t396 l396
def t399 := AffineClosure.negative t395 l395
def l399 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,1,1,-1]
def t400 := AffineClosure.positive t399 l399
def t401 := AffineClosure.negative t399 l399
def l401 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,-1,1,1,1,-1]
def t402 := AffineClosure.positive t401 l401
def t403 := AffineClosure.negative t401 l401
def l403 : Linear 13 := ![1,-1,-1,-1,-1,-1,1,1,-1,1,1,-1,1]
def t404 := AffineClosure.positive t403 l403
def l404 : Linear 13 := ![1,1,-1,-1,1,-1,1,1,-1,1,-1,-1,1]
def t405 := AffineClosure.positive t404 l404
def t406 := AffineClosure.negative t404 l404
def t407 := AffineClosure.negative t403 l403
def t408 := AffineClosure.negative t380 l380
def l408 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,-1,1]
def t409 := AffineClosure.positive t408 l408
def l409 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,1,-1,1,1,-1]
def t410 := AffineClosure.positive t409 l409
def l410 : Linear 13 := ![-1,1,1,1,-1,1,-1,1,1,1,-1,-1,-1]
def t411 := AffineClosure.positive t410 l410
def l411 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,1,-1,1,1]
def t412 := AffineClosure.positive t411 l411
def t413 := AffineClosure.negative t411 l411
def t414 := AffineClosure.negative t410 l410
def t415 := AffineClosure.negative t409 l409
def t416 := AffineClosure.negative t408 l408
def l416 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,1,-1,1,1]
def t417 := AffineClosure.positive t416 l416
def t418 := AffineClosure.negative t416 l416
def t419 := AffineClosure.negative t361 l361
def l419 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,1,1,1,1,-1]
def t420 := AffineClosure.positive t419 l419
def l420 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,1,-1,1,1,-1]
def t421 := AffineClosure.positive t420 l420
def l421 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,-1,-1,1]
def t422 := AffineClosure.positive t421 l421
def t423 := AffineClosure.negative t421 l421
def t424 := AffineClosure.negative t420 l420
def l424 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,-1,1]
def t425 := AffineClosure.positive t424 l424
def l425 : Linear 13 := ![1,1,-1,-1,1,-1,1,1,-1,1,-1,-1,1]
def t426 := AffineClosure.positive t425 l425
def t427 := AffineClosure.negative t425 l425
def t428 := AffineClosure.negative t424 l424
def l428 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,1,-1,1,-1]
def t429 := AffineClosure.positive t428 l428
def l429 : Linear 13 := ![1,1,-1,-1,1,-1,1,1,-1,1,-1,-1,1]
def t430 := AffineClosure.positive t429 l429
def t431 := AffineClosure.negative t429 l429
def t432 := AffineClosure.negative t428 l428
def t433 := AffineClosure.negative t419 l419
def l433 : Linear 13 := ![1,1,-1,-1,-1,-1,1,1,-1,1,1,1,-1]
def t434 := AffineClosure.positive t433 l433
def l434 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,1,1,-1,1,-1]
def t435 := AffineClosure.positive t434 l434
def t436 := AffineClosure.negative t434 l434
def t437 := AffineClosure.negative t433 l433
def l437 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,-1,-1,1,1,-1]
def t438 := AffineClosure.positive t437 l437
def t439 := AffineClosure.negative t437 l437
end W113Vega13.C08

namespace W113Vega13.C08.N366
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t366
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t366.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x25e54,0x1101021010011,[.raw 2 0x177ddf5 8 0x136020b04012f02]⟩,⟨2,0x1db26,0x1121001010011,[.raw 2 0x177ddf5 10 0x135020c020106012f02]⟩,⟨2,45746,0x1001021010011,[.raw 2 0x1f7ddf5 8 0x13602012f020b04]⟩,⟨2,0x1ff0f,0x10110201100,[.raw 2 0x3dd7f5f 23 0x12f020a38052d052c2823021d02190a130411020d2813]⟩,⟨2,59432,0x110011000211,[.raw 2 0x35f5ff5 8 0x12d020604013102]⟩,⟨2,5191,0x121001010011,[.raw 2 0x377ddf5 10 0x135020104012f020c04]⟩,⟨2,0x3eeab,0x110010000211,[.raw 2 0x35f7ff5 8 0x12d020131020604]⟩,⟨2,2828,0x110010000112,[.raw 2 0x35f7fd7 21 0x12d02053205310f2e0a24021d0417021402131911]⟩,⟨2,0x18d92,0x110101001102,[.raw 2 0x35ddf5f 23 0x132021934012b3222021d021a16190a18021028015013]⟩,⟨2,0x1d34d,0x1101001012011,[.raw 2 0x177ddf5 6 0x13802012f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t366.length) := [(1863,0,0),(1891,0,1),(2172,0,2),(3715,0,3),(1847,0,4),(2516,0,5),(1400,0,6),(2868,0,7),(2027,0,8),(1205,0,9),(2657,0,10),(2752,0,11),(1885,0,12),(2250,1,1),(2026,1,2),(2221,1,3),(1719,1,4),(2388,1,5),(3654,1,6),(2397,1,7),(3191,1,8),(2965,1,9),(2002,1,10),(3358,1,11),(2237,1,12),(0xd67df,1,17),(0x46abc,1,18),(0x3a94c,1,42),(0x14f9b8,1,50),(0x1f3c9e,1,52),(0xef424,1,54),(0x274c01,1,55),(0x25ae36,1,56),(1616,2,2),(1655,2,3),(3125,2,4),(2434,2,5),(2762,2,6),(2612,2,7),(2012,2,8),(2144,2,9),(1963,2,10),(2062,2,11),(2707,2,12),(2286,3,3),(1878,3,4),(2481,3,5),(851,3,6),(1949,3,7),(2383,3,8),(1865,3,9),(2742,3,10),(2637,3,11),(2666,3,12),(1646,4,4),(2579,4,5),(2697,4,6),(2581,4,7),(2076,4,8),(2498,4,9),(1968,4,10),(2037,4,11),(3070,4,12),(1100,5,5),(2666,5,6),(2956,5,7),(2152,5,8),(2770,5,9),(2233,5,10),(1978,5,11),(2263,5,12),(1852,6,6),(1822,6,7),(3051,6,8),(2687,6,9),(1999,6,10),(3102,6,11),(2733,6,12),(0x102cd2,6,29),(687,7,7),(2500,7,8),(1218,7,9),(2537,7,10),(3128,7,11),(2727,7,12),(1476,8,8),(3366,8,9),(2648,8,10),(2519,8,11),(2127,8,12),(1786,9,9),(2804,9,10),(2713,9,11),(3269,9,12),(70900,9,32),(1690,10,10),(2199,10,11),(1784,10,12),(1291,11,11),(1641,11,12),(0x1de3e,11,29),(0x26ce8,11,44),(1604,12,12),(59746,12,43),(67326,14,29),(60473,16,46),(0x3e461,16,50),(0xb7b9a,17,53),(0xbff10,17,56),(0xd1f4c,24,44),(0x570fa,24,56),(0x3122c,25,44),(0xb9061,25,53),(0x5f6ac,25,56),(0x5120f,27,53),(0x4ef37,29,36),(0x34860,29,37),(0x56b28,29,44),(0x2acaa,29,45),(92340,29,48),(0x736ea,29,51),(40344,29,53),(0xbf860,29,56),(36638,30,44),(0x2edc6,31,53),(625,32,43),(0x56f0b,32,49),(90815,32,50),(0x395f8,32,51),(0x6522c,32,56),(27171,35,43),(49821,35,45),(0x179de9,35,51),(0x55198,35,52),(0x75b85,35,54),(68374,36,43),(0x4212e,36,44),(0x17ed2d,36,45),(0x136d7e,36,49),(0xc34b2,36,53),(30348,37,43),(85,38,43),(40770,43,52),(88883,43,53),(3849,43,55),(40607,43,56),(0xb9ff8,44,48),(0x16d661,44,51),(0x193f0a,44,52),(0x329b2,45,46),(0x85b43,45,50),(0x1db8c,45,55),(0x1ae75d,45,56),(0xa7bf2,46,48),(0x199834,46,52),(0x16ce44,46,54),(0x54185,47,53),(0x6ba00,48,53),(46573,49,53),(0x7cfda,49,54),(82737,50,52),(0x1ad28,53,54),(0x43418,54,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(596,![29,-6,-26,40,-22,4,-39,-14,6,-11,23,10,-7]),(963,![27,20,-5,-6,-20,21,31,17,-26,-40,-11,16,-24]),(36503,![0,1,-2,0,-3,-3,2,4,1,2,3,-4,0]),(577,![6,0,-7,0,-5,18,-26,-40,13,-21,14,23,14]),(1348,![37,33,-3,-3,-14,-8,11,16,-5,-40,-15,27,-34]),(0x317ef,![0,1,0,-4,2,2,0,0,-1,0,-2,-1,1]),(376,![2,11,-4,-40,18,22,0,-3,-10,0,-19,-7,8]),(389,![23,-40,17,10,16,1,-26,11,-27,-31,-6,-18,3]),(850,![4,24,-2,40,10,1,0,-4,-6,2,-40,1,35])]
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
theorem conclusion : AffineWireTree.Solves t366 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N366

namespace W113Vega13.C08.N369
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t369
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t369.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x215166e4737ced3f0bb6,0x1001020110001,[.raw 2 0x1f7f5fd 8 0x139022204013002]⟩,⟨2,0x319d9df1a1f0c947a4d8,0x110010000211,[.raw 2 0x35f7ff5 8 0x12d020131020604]⟩,⟨2,0x62cb318c0cb86f4538c,0x110010001102,[.raw 2 0x35f7f5f 25 0x133020538053705320a31052e0a24021d0419041314011415]⟩,⟨2,0x13be30ee319e8ba8debc,0x120101010001,[.raw 2 0x37dddfd 14 0x135022404013a01370131022308]⟩,⟨2,0x2f17acc3cfa4b33cb66,0x20110101100,[.raw 2 0x3fd775f 10 0x12f020135020c020106]⟩,⟨2,0x11ef8c85332e432f86a8,0x10120101100,[.raw 2 0x3ddf75f 8 0x12f020136020b04]⟩,⟨2,0x1b65d2c06a831640ed2,0x10110200110,[.raw 2 0x3dd7fd7 10 0x138020104012e020b04]⟩,⟨2,0x39ff3ddf8886d82d2dc,0x1121001011001,[.raw 2 0x177dd7d 14 0x13a0135012e020c080138020104]⟩,⟨2,0x701bb3bb01044744b6a,0x1000110121100,[.raw 2 0x1fd775f 16 0x13a01390131022402230a0135020104]⟩,⟨2,0x170aaedf0facebf28294,0x1021011000011,[.raw 2 0x1f75ff5 28 0x13702323a323505333731022b6e222e20041d021a1610020f01aa17]⟩,⟨2,0x38aa2e0b3175eecd2dc,0x121001011011,[.raw 2 0x377dd75 14 0x13a0135012e0201080138020c04]⟩,⟨2,0x3b7cfb00b8fa85e5e00,0x111001020011,[.raw 2 0x357dff5 16 0x135020104013a01390131022402230a]⟩,⟨2,0x346eb8f4086dacbec4,0x1020110100100,[.raw 2 0x1fd77df 14 0x138020c04013a0135012e020108]⟩,⟨2,0xe078ee0c89ef220598,0x1020110101100,[.raw 2 0x1fd775f 10 0x12f020c040135020104]⟩,⟨2,0x882b6130502409f185a,0x1021010101110,[.raw 2 0x1f77757 14 0x13a013701310223080135022404]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t369.length) := [(0x851e1634b4186ed3e34c,1,13),(0xa02b4838d2cbee56854,1,14),(0x22abdd1728170084ec14,1,16),(0x5d5d9385854308a9ac,1,18),(0x3db05da1c46c595da40,1,40),(0x19372c1a75cdbe62202c,1,42),(0x1e18ef9c6b2f13cd4374,9,57),(0x1d4474d5b78031e0212,12,43),(0xbc1ae0ca5f93b6035c38,12,45),(0x153113f12fa8cdacbfac,13,46),(0x10b4ffda483a277648c0,14,44),(0x2caa2fd80b02f57cd30,14,45),(0xb95b5c65121f2179ab2,16,44),(0x3fb904f33c21abeb1c94,16,49),(0x62e163ea335d7b9aab4,17,17),(0x907b9644f21458593c,17,29),(0xbdb0953a6e5595b9f18,17,44),(0x2e143634cc36d92bfa0a,17,49),(0x2481d32ac3ee56223650,17,53),(0xa1106ba7e1624ee129c,18,35),(0x32c102a6735bddf73430,18,44),(0x1f1abdd478df504a37d2,18,58),(0xf09c825ac9012953c92,19,44),(0x7cd2be24d548b59db38,19,52),(0x398e2beddc69564a6d2a,19,53),(0x78d1a499274f809dbf3c,20,58),(0x40ae962467df34955ce8,22,57),(0x26c610ac6f67126701d2,22,58),(0x5515bc800253a9f4cb2,23,58),(0x40b7684ed0a8349b148,24,49),(0x1c26f6d7bfd70f336168,24,55),(0x77ef0c4cd1a847f89b80,25,49),(0x42c1aa75ef44a3ecec84,26,35),(0x108e1740156c48f41b12,26,46),(0x213e4c48767a760284,26,54),(0x32c685dc31876203cfe8,27,55),(0x3d023064d61a77ae86c,29,29),(0x9c7675df60cd859e18,29,53),(0x2e6e76c20b86dcc237f8,30,35),(0xf2a5c815ba0056987ba,30,46),(0x829eda9bdce1986c1634,31,35),(0xa9e3aa843f1d0c389e4,31,58),(0xc73296419d91cd39d86,32,50),(0xd923aaf3c587e1eecd0,33,58),(0x72067997596174fae3e,35,42),(0x117214f22c12422ff4f8,35,43),(0xf21f9d15a35103fca82,36,43),(0x42cd62a2cdbb327955d,38,46),(0x15fecc9cc08e4bd70c4,38,49),(0xbc434aaef12942736d,40,58),(0x2a19cb7831c50dc81cb,41,46),(0x91691a8954db9c9a76b,42,58),(0x69f88b9527bdb53232,43,43),(0x23222b96078fd69d33b,43,52),(0x950a33c6932a09b3505,43,53),(0x49c847a12f3cc57924f,43,54),(0x367c7031d251339c20a,43,57),(0x16426d4376bdf0b6d2e3,43,58),(0x377fa2268e074dfa7a0,44,44),(0x5ec100e429772ceb92be,44,51),(0x40520c1e6042d54e21a1,44,52),(0x8b67c223005e8c9073b,45,46),(0x5d0d7239587d4ca43c7d,45,52),(0x20870ca6c5438b23232a,45,54),(0xf37a87ca498ef48b853e,46,52),(0xac6d9364d63112df2d3,47,55),(0xb545f590ccf0ddf7ac2,49,52),(0x30898fbba92e49bb2f8a,49,54),(0x2a05cc76cfe293137032,49,57),(0xbd0dc77f01404f2868e,50,50),(0x416f65c3b15fb8907727,50,53),(0xe177ef215d2761b8fd8a,50,58),(0x2a001856308004a96a12,52,52),(0x4f454f1120ac5200b04f,55,55),(0x53b09c66958bd7b79882,55,57),(0x5361f184714145d02b3b,56,56),(0x4b0a453d35e0198a15ef,56,57)]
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
theorem conclusion : AffineWireTree.Solves t369 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N369

namespace W113Vega13.C08.N371
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t371
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t371.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 24 → CachedRows.Data := ![⟨2,0xc64341e47746680dca,0x1101021010011,[.raw 2 0x177ddf5 8 0x136020b04012f02]⟩,⟨2,0x2642a00f2800f129a64,0x1001010110002,[.raw 2 0x1f775ff 36 0x3c23b01c83903db3802933419330b2b012801d2196418141106d20b07cf170132020104]⟩,⟨2,0x4a865872d88cb36226e,0x1001010110012,[.raw 2 0x1f775f7 23 0x1934012b3222021d021a16190a18021028015013013202]⟩,⟨2,0x26bc8db5f4f871cbb76,0x1001001210001,[.raw 2 0x1f7ddfd 17 0x13a02053b052d041e021d021802100a0d]⟩,⟨2,0x66f6b12516727f1ba0,0x1101001210001,[.raw 2 0x177ddfd 8 0x13a020b04012702]⟩,⟨2,0x4e1ddfaebd7efa76f90,0x1001021010001,[.raw 2 0x1f7ddfd 17 0x13902053b052d041e021d021802100a0d]⟩,⟨2,0x4617dbd2d3f0efcdcdc,0x1001011020011,[.raw 2 0x1f75ff5 17 0x13602053b052d0420021d021802100a0d]⟩,⟨2,0x855163464618a3be8e,0x110121001110,[.raw 2 0x35ddf57 34 0x1300203c23b01c83903db3802933419330b2b012801d2196418141106d20b07cf17]⟩,⟨2,0x6928451df019f36ab6,0x110112001110,[.raw 2 0x35d7f57 6 0x13002013a02]⟩,⟨2,0x384e1744e2b1abe7fc8,0x110011000211,[.raw 2 0x35f5ff5 8 0x12d020604013102]⟩,⟨2,0x187fdffa18b9aba6ce0,0x10110200110,[.raw 2 0x3dd7fd7 10 0x138020104012e020b04]⟩,⟨2,0x2ade42506ec35b2bb36,0x10110201110,[.raw 2 0x3dd7f57 8 0x12702013a020b04]⟩,⟨2,0x788468d7ea228b48566,0x1001100111200,[.raw 2 0x1f5f57f 8 0x13102012d020604]⟩,⟨2,0x9f3ef8ede9adba84712,0x1021011000011,[.raw 2 0x1f75ff5 17 0x13702053b052d0420021d021802100a0d]⟩,⟨2,0x7c14684ec186dd9a136,0x1020110101100,[.raw 2 0x1fd775f 10 0x12f020c040135020104]⟩,⟨2,0x185a9fc3e0aca063a4e,0x1001002110001,[.raw 2 0x1f7f5fd 6 0x13a02013002]⟩,⟨2,0x779432809755c604202,0x1001020110001,[.raw 2 0x1f7f5fd 34 0x3c23b01c83903db3802933419330b2b012801d2196418141106d20b07cf17013002]⟩,⟨2,0x9def3b79461efcdc68e,0x110010000211,[.raw 2 0x35f7ff5 8 0x12d020131020604]⟩,⟨2,0x312bac69df201b3bc48,0x1121001011001,[.raw 2 0x177dd7d 12 0x135020c0203060138020104]⟩,⟨2,0x1ef7501e54d1b857afc,0x1101021011011,[.raw 2 0x177dd75 10 0x136020b020306013802]⟩,⟨2,0x22907e75554dfba1bd4,0x110010001102,[.raw 2 0x35f7f5f 25 0x133020f3a0a36053205310a270a24021d021406130a011915]⟩,⟨2,0x5e9d1af58a7043125a4,0x121001010001,[.raw 2 0x377ddfd 21 0x135020536052e052c05270a240220041404101411]⟩,⟨2,0x4324947f6e769d485a,0x121001011001,[.raw 2 0x377dd7d 12 0x1350203040138020c020106]⟩,⟨2,0x28ee8454c0096291084,0x120100111100,[.raw 2 0x37df55f 17 0x53b052d0420021d021802100a0d013702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t371.length) := [(0x44ea264bb0bed56a8de,1,42),(0x3a9c907d8ebe66eabbc,9,25),(0x4a0792efccdcb217200,13,17),(0x9c61a14bea35f8c87c2,13,49),(0x15c0d28db3358291d3b2,13,59),(0xd52803ae83afa646b70,14,54),(0xc71b0f977390a0de674,15,45),(0x24889145b4be847e180c,15,59),(0x4ad82e7660db10ca9e0,16,16),(0x1f55df24703009d7716c,16,36),(0x80e9d06bf43cdcce392,16,44),(0x7d392969370f768ac2c,17,17),(0x3d99874bc76bf8d06b4,17,25),(0x5d21f43927e06b4fdc8,17,29),(0x71be6b3e97ec41a97fc,17,32),(0xc4399c548bea419b54,17,35),(0xd33c220f4aef2ffb32,17,43),(0x126f67452568285d9e2,17,45),(0x1f44a9fd8f31cc4e3778,18,45),(0x8fec001342a6aec114,19,19),(0xd3d9275d17121bb998,20,20),(0x5fbac4b205b41bf6794,20,24),(0x17b30670126e3dad081e,22,54),(0x1a6d2494674aed1eebc,23,59),(0x69486bbc737c91b65c0,24,35),(0xf99fb3a0a767f27c606,24,49),(0xbd56b78b556956e464e,24,52),(0x5be0f492d5ad0e4ff56,24,53),(0x18c81a0410fbff85ee62,24,58),(0xa50f84ab7866bbbd6c6,24,59),(0x2801fb7ac8ff3045434,25,25),(0x27bdfb9d50a091459d4,25,29),(0x65b0b8b897f395f2e42,25,53),(0x6207aa852022d9c7578,25,57),(0x6ec0828bfec2faad058,26,52),(0x24946004d3f97a90608,27,29),(0x34b7ca450daea54373a,27,53),(0x169beb2fad7ede915e06,27,55),(0xa16e02aeb5f09c8804c,29,29),(0x23f2939e235f8fd2020,29,31),(0xa9dfbedc930844b1ea8,29,32),(0x3292c18be3c66871f20,29,33),(0x1aafa1a3e148a1e182,29,43),(0x1b5895d8791e66d59d20,29,57),(0x62cb7dc3fd1934ba152,30,50),(0x1a23fa61566d8fc78016,30,56),(0x42231e4e86b5a6c4720,31,51),(0xdd1525425e52bb00296,31,52),(0x75e014a0793a9f87dd0,31,59),(0xc1790e737b50a621d0,32,32),(0xf43437b79b34172c84,32,48),(0x5243a2900553aaf5782,32,51),(0x816e05a23b570db2c4,33,33),(0x421757e3824a3b1cc54,33,48),(0x16056403dfc3ac09b05a,33,51),(0x28d5936ff40b4c9f504,36,43),(0xa92e58ab8439f8f826,38,45),(0x658d8ab6f7d4890e35,38,49),(0x2209080efacf5e2f8a5,38,59),(0x382f3347304888b2078,41,59),(0x19abc8e56290fc5eabe,42,45),(0x130bd4753806a234f5,42,52),(0x15ba9688290a7eaeb2,43,43),(0x269a0fb8d92edc708dee,44,51),(0x397e101190a9d3208eec,44,52),(0x7552264c7552d590db7,48,50),(0x131abc9c37b962f4d394,53,57),(0x21ee315c4bd63f62c948,56,56)]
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
theorem conclusion : AffineWireTree.Solves t371 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N371

namespace W113Vega13.C08.N373
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t373
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t373.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0x35bb6c8,0x1101021010001,[.raw 2 0x177ddfd 8 0x139020b04012702]⟩,⟨2,0x68fef47,0x110011000211,[.raw 2 0x35f5ff5 10 0x13b012e012d06013102]⟩,⟨2,0x1664d43,0x1101001210001,[.raw 2 0x177ddfd 8 0x13a020b04012702]⟩,⟨2,0x3a53f38,0x1001001210001,[.raw 2 0x1f7ddfd 19 0x13a0205330a22041e021d021802100a010f0f]⟩,⟨2,0xe733bd,0x110011000201,[.raw 2 0x35f5ffd 12 0x13b013a0133060131020104]⟩,⟨2,0x2b64846,0x120101010001,[.raw 2 0x37dddfd 10 0x135022404013c020904]⟩,⟨2,0x691c939,0x1121001010001,[.raw 2 0x177ddfd 8 0x135020c04012702]⟩,⟨2,0x40aee11,0x1001010110002,[.raw 2 0x1f775ff 10 0x1390222040132020104]⟩,⟨2,0x7480cc,0x20110101110,[.raw 2 0x3fd7757 8 0x127020135020c04]⟩,⟨2,0x26b3307,0x10110201110,[.raw 2 0x3dd7f57 8 0x12702013a020b04]⟩,⟨2,0xd6351d,0x1001010110012,[.raw 2 0x1f775f7 23 0x1934012b3222021d021a16190a18021028015013013202]⟩,⟨2,0x1736654,0x110101001112,[.raw 2 0x35ddf57 10 0x1320201040139022204]⟩,⟨2,0x108b8d7,0x121001010011,[.raw 2 0x377ddf5 10 0x135020104012f020c04]⟩,⟨2,0x27ef723,0x121001011011,[.raw 2 0x377dd75 12 0x13502030201060138020c04]⟩,⟨2,0x3493154,0x1021010101110,[.raw 2 0x1f77757 10 0x13c0209040135022404]⟩,⟨2,0x2e0faa0,0x110010000211,[.raw 2 0x35f7ff5 10 0x12d02013b0131012e06]⟩,⟨2,0xcca798,0x110010001112,[.raw 2 0x35f7f57 27 0x1330201041e3a05390f380a370a3214311424041d06170a133c15]⟩,⟨2,0x74e12f0,0x110010000112,[.raw 2 0x35f7fd7 21 0x12d02053205310f2e0a24021d0417021402131911]⟩,⟨2,0x1427b2b,0x1001020110001,[.raw 2 0x1f7f5fd 8 0x139022204013002]⟩,⟨2,0x6310344,0x1020110101100,[.raw 2 0x1fd775f 10 0x12f020c040135020104]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t373.length) := [(0x6a446,0,0),(0xd48a3,0,1),(0xd489a,0,2),(0xd48a0,0,3),(0xd48e5,0,4),(0xd498c,0,5),(0xd4936,0,6),(0xd4859,0,7),(0xd4755,0,8),(0xd4a8e,0,9),(0xd48e4,0,10),(0xd4a31,0,11),(0xd463b,0,12),(0x6a444,1,1),(0xd4897,1,2),(0xd48d3,1,3),(0xd489a,1,4),(0xd48cf,1,5),(0xd48b9,1,6),(0xd488e,1,7),(0xd48db,1,8),(0xd4897,1,9),(0xd487b,1,10),(0x1201f520,1,11),(0xd48a9,1,12),(0xda85ef6,1,13),(0x19014fbd,1,14),(0x212697e,1,19),(0x27a751b3,1,27),(0x3d8c2bbc,1,57),(0x6a50f,2,2),(0xd48a2,2,3),(0xd49e5,2,4),(0xd4718,2,5),(0xd4752,2,6),(0xd47c9,2,7),(0xd49c9,2,8),(0xd4632,2,9),(0xd47ba,2,10),(0xd48ef,2,11),(0xd4b49,2,12),(0x6a45d,3,3),(0xd488a,3,4),(0xd48a9,3,5),(0xd48b5,3,6),(0xd4890,3,7),(0xd48b1,3,8),(0xd48b7,3,9),(0xd488d,3,10),(0xd48a8,3,11),(0xd489e,3,12),(0x502115d,3,13),(0x283b5ef,3,32),(0x20d8857,3,33),(0x22781901,3,44),(0x592f7933,3,50),(0x6a5a7,4,4),(0xd49d9,4,5),(0xd47c5,4,6),(0xd45a2,4,7),(0xd4798,4,8),(0xd4837,4,9),(0xd4773,4,10),(0xd4c8c,4,11),(0xd4766,4,12),(0x6a685,5,5),(0xd4976,5,6),(0xd45e5,5,7),(0xd463b,5,8),(0xd4a7c,5,9),(0xd483a,5,10),(0xd4c4d,5,11),(0xd43b3,5,12),(0x6a499,6,6),(0xd48c7,6,7),(0xd4891,6,8),(0xd4894,6,9),(0xd4938,6,10),(0xd4831,6,11),(0xd47bd,6,12),(0x6a62a,7,7),(0xd4ac2,7,8),(0xd4793,7,9),(0xd49ff,7,10),(0xd436a,7,11),(0xd4bfa,7,12),(0x6a4da,8,8),(0xd48e5,8,9),(0xd48f9,8,10),(0xd4696,8,11),(0xd4afe,8,12),(0x6a32b,9,9),(0xd490e,9,10),(0xd487d,9,11),(0xd47c1,9,12),(0x91fb2ff,9,57),(0x557580ba,9,60),(0x6a49c,10,10),(0xd46c1,10,11),(0xd48f7,10,12),(0x6a72c,11,11),(0xd4504,11,12),(0xec608c6,11,45),(0xaaf70db2,11,46),(0x6a735,12,12),(0x1a3d0a22,17,53),(0xdeae4ed,18,53),(0x60181c,22,60),(0x27413f1,24,44),(0x10221d4,24,53),(0xf686429,24,58),(0x6b9aa0d,25,44),(0x14ec865f,29,53),(0x40274da,29,54),(0x806d2ca,29,57),(0x14098c6c,30,44),(0x1352964e,31,53),(0x96a69b20,35,46),(0x1a811d6a,35,49),(0x94e638,35,52),(0xdfefd58,36,45),(0x3b971e73,36,51),(0x81357ca,36,53),(0x35603a4,39,44),(0x4c81fe3,43,46),(0xcce906,43,51),(0xe002df,43,52),(0xa31e6c,43,53),(0xde4ce4,43,55),(0x4d00f3d,44,47),(0x4626a876,44,52),(0x158fe10f,44,57),(0x29cfd8d7,45,45),(0x1effecd,45,51),(0x2190428,45,52),(0x41aa83de,45,53),(0x1aded24,45,54),(0x3b9c379c,45,57),(0x8fc12734,45,59),(0x56dcae91,46,52),(0x70372b68,46,57),(0x6f29399d,46,59),(0x2ba37e,46,60),(0x12aded54,48,58),(0x3ad8d26e,49,52),(0x285640ab,49,57),(0x336b6fca,49,60),(0x4faff0b,50,52),(0x7d0b0cb,50,60),(0x103e0132,51,53),(0x304f286b,51,60),(0x20733d7c,53,54),(0x19d13bc8,53,57),(0xd4d33e2,57,58),(0x34fb9400,58,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x56665,![14,0,-12,0,17,37,3,-31,-19,6,-7,36,-40]),(0x10e23d,![1,0,-33,0,-40,10,21,35,-4,28,23,-38,-22]),(0x2a9f1d5,![3,0,-3,0,2,-4,2,-2,1,2,1,2,-2]),(0xd8421,![21,0,-12,0,8,9,-10,-20,8,-40,-4,6,7]),(0x5077700,![1,0,-2,0,-3,0,4,2,0,-2,1,-1,-1]),(0xa031d06,![1,0,-1,0,-2,4,-3,2,-3,0,-1,-2,3])]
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
theorem conclusion : AffineWireTree.Solves t373 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N373

namespace W113Vega13.C08.N374
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t374
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t374.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,16978,0x1101021010001,[.raw 2 0x177ddfd 8 0x139020b04012702]⟩,⟨2,72554,0x1001021010001,[.raw 2 0x1f7ddfd 19 0x1390205330a22041e021d021802100a010f0f]⟩,⟨2,59919,0x1101001210001,[.raw 2 0x177ddfd 8 0x13a020b04012702]⟩,⟨2,34319,0x110011000201,[.raw 2 0x35f5ffd 12 0x13b013a0133060131020104]⟩,⟨2,0x21314,0x1001010110002,[.raw 2 0x1f775ff 10 0x1390222040132020104]⟩,⟨2,44235,0x121001010001,[.raw 2 0x377ddfd 21 0x135020536052e052c05270a240220041404101411]⟩,⟨2,77630,0x121001010011,[.raw 2 0x377ddf5 10 0x135020104012f020c04]⟩,⟨2,84296,0x1121001010001,[.raw 2 0x177ddfd 8 0x135020c04012702]⟩,⟨2,16410,0x10210100110,[.raw 2 0x3df77d7 12 0x138020104013c020c020306]⟩,⟨2,41907,0x10210101110,[.raw 2 0x3df7757 8 0x12702013c020c04]⟩,⟨2,56339,0x10120101100,[.raw 2 0x3ddf75f 8 0x12f020136020b04]⟩,⟨2,17764,0x10110200110,[.raw 2 0x3dd7fd7 10 0x138020104012e020b04]⟩,⟨2,16040,0x110101001112,[.raw 2 0x35ddf57 10 0x1320201040139022204]⟩,⟨2,3550,0x121001011001,[.raw 2 0x377dd7d 12 0x1350203040138020c020106]⟩,⟨2,3811,0x1121001011001,[.raw 2 0x177dd7d 12 0x135020c0203060138020104]⟩,⟨2,0x1f978,0x110010000211,[.raw 2 0x35f7ff5 10 0x12d02013b0131012e06]⟩,⟨2,43692,0x1010010000211,[.raw 2 0x1df7ff5 12 0x12c02013c01310130022308]⟩,⟨2,0x1cd10,0x1010010001211,[.raw 2 0x1df7f75 14 0x12c020304013c013b0131022308]⟩,⟨2,4870,0x110010000112,[.raw 2 0x35f7fd7 21 0x12d02053205310f2e0a24021d0417021402131911]⟩,⟨2,10479,0x100100111102,[.raw 2 0x37df55f 16 0x13c013301310224022302010c013702]⟩,⟨2,11819,0x1010210100100,[.raw 2 0x1df77df 12 0x138020c04013c0203020106]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t374.length) := [(8526,0,0),(17204,0,1),(17587,0,2),(17328,0,3),(17300,0,4),(16836,0,5),(17232,0,6),(17212,0,7),(17309,0,8),(17279,0,9),(17058,0,10),(17418,0,11),(17941,0,12),(8650,1,1),(17267,1,2),(17194,1,3),(17134,1,4),(17226,1,5),(17250,1,6),(17292,1,7),(17231,1,8),(17213,1,9),(17294,1,10),(17256,1,11),(17223,1,12),(0x110d5c,1,13),(0x5c29c,1,14),(0x9aa18,1,37),(13873,1,38),(0xfa01d,1,60),(8230,2,2),(17225,2,3),(16829,2,4),(17851,2,5),(17303,2,6),(17451,2,7),(17460,2,8),(17116,2,9),(17439,2,10),(16795,2,11),(16290,2,12),(8602,3,3),(17290,3,4),(17189,3,5),(17210,3,6),(17219,3,7),(17197,3,8),(17184,3,9),(17234,3,10),(17238,3,11),(17200,3,12),(0x5be46,3,14),(0x22299,3,33),(0x11b34d,3,51),(0x30f154,3,53),(8842,4,4),(18526,4,5),(17130,4,6),(16542,4,7),(17043,4,8),(16951,4,9),(17352,4,10),(17258,4,11),(16079,4,12),(9178,5,5),(16988,5,6),(15886,5,7),(16363,5,8),(16947,5,9),(17330,5,10),(17984,5,11),(16657,5,12),(8802,6,6),(17406,6,7),(17263,6,8),(17291,6,9),(17362,6,10),(16928,6,11),(17065,6,12),(9121,7,7),(17595,7,8),(17701,7,9),(17130,7,10),(16912,7,11),(18179,7,12),(8679,8,8),(17374,8,9),(17073,8,10),(17301,8,11),(18076,8,12),(8830,9,9),(17295,9,10),(16729,9,11),(16966,9,12),(0x80581,9,57),(8685,10,10),(17218,10,11),(16959,10,12),(8797,11,11),(17095,11,12),(9015,12,12),(0x4b35e,13,46),(0xb63da,13,60),(51032,14,53),(28742,14,54),(43492,16,46),(0xa5069,16,58),(6204,17,43),(0x42555,17,53),(0x1bec4,24,35),(0x1f4ca,24,55),(0x63296,29,44),(0x33ec7,29,60),(0x340a3,32,60),(0x51767,35,35),(0x345e15,35,45),(0xa92ff,35,53),(62472,35,56),(0x312565,35,57),(0x11c2fe,36,45),(0x2f09de,36,51),(0x5f1ad,36,60),(0x84c54,39,55),(67037,43,44),(22919,43,46),(9332,43,49),(22879,43,52),(16783,43,58),(7860,43,60),(0x13d5f8,44,48),(0x28cf8,44,51),(0x1942b3,44,52),(0xae704,44,60),(23729,45,48),(0xc1a89,45,52),(0xa02c4,45,55),(29511,45,57),(0xff518,46,52),(0x483a0,46,57),(0x44e1d,47,51),(0x661ae,47,52),(0x53fec,47,55),(0x6bbc5,48,51),(0x7cd3d,48,53),(0x45955,49,52),(0x4b278,49,57),(0x31591,50,54),(0x86a25,50,57),(0x7458c,51,52),(0xb5e96,53,53),(0x60192,53,54),(0x1a82f,53,55),(0x112126,53,60),(0x7c1da,54,55),(0x30ef1,54,58),(0x59d39,55,56),(0x141596,57,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(782,![16,0,-18,0,-2,12,-23,-14,10,-32,-15,37,40]),(1155,![19,0,-40,0,-25,24,-2,13,17,-10,4,-15,-29]),(95,![9,0,0,0,-2,-11,40,-9,-4,-26,7,4,-1]),(979,![8,0,-5,0,-27,-40,4,33,18,9,-6,-12,30])]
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
theorem conclusion : AffineWireTree.Solves t374 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N374

namespace W113Vega13.C08.N375
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t375
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t375.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,6824,0x1001100111200,[.raw 2 0x1f5f57f 8 0x13102012d020604]⟩,⟨2,56003,0x110110200110,[.raw 2 0x35d7fd7 10 0x138020b020106012e02]⟩,⟨2,9675,0x1101021010011,[.raw 2 0x177ddf5 8 0x136020b04012f02]⟩,⟨2,203,0x110011000211,[.raw 2 0x35f5ff5 8 0x12d020604013102]⟩,⟨2,77071,0x121001010011,[.raw 2 0x377ddf5 10 0x135020104012f020c04]⟩,⟨2,27521,0x1121001010011,[.raw 2 0x177ddf5 10 0x135020c020106012f02]⟩,⟨2,60515,0x1001010110012,[.raw 2 0x1f775f7 22 0x19639019634062b01290a1a78193c1802c50f013202]⟩,⟨2,0x1e03e,0x1021011000011,[.raw 2 0x1f75ff5 11 0x137021939012b01261907]⟩,⟨2,16517,0x1121001011011,[.raw 2 0x177dd75 12 0x135020c0203020108013802]⟩,⟨2,35058,0x1101001211001,[.raw 2 0x177dd7d 10 0x12e020b040138020104]⟩,⟨2,30968,0x1001021010011,[.raw 2 0x1f7ddf5 8 0x13602012f020b04]⟩,⟨2,0x1fd33,0x110101001102,[.raw 2 0x35ddf5f 22 0x13202019639019634062b01290a1a78193c1802c50f]⟩,⟨2,0x32331,0x110010000211,[.raw 2 0x35f7ff5 8 0x12d020131020604]⟩,⟨2,37258,0x110010000112,[.raw 2 0x35f7fd7 21 0x12d02053205310f2e0a24021d0417021402131911]⟩,⟨2,37370,0x1001001211001,[.raw 2 0x1f7dd7d 10 0x12e020138020b020106]⟩,⟨2,0x23ab7,0x1020110101100,[.raw 2 0x1fd775f 10 0x12f020c040135020104]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t375.length) := [(2668,0,0),(5542,0,1),(6256,0,2),(5659,0,3),(6566,0,4),(5471,0,5),(5108,0,6),(5274,0,7),(4791,0,8),(5316,0,9),(5356,0,10),(5865,0,11),(5768,0,12),(3397,1,1),(5488,1,2),(5315,1,3),(4348,1,4),(4365,1,5),(6646,1,6),(6006,1,7),(6175,1,8),(6354,1,9),(6004,1,10),(5851,1,11),(5648,1,12),(4310,1,19),(0x10840d,1,45),(0x119ba4,1,50),(0xde5ac,1,52),(2292,2,2),(5480,2,3),(4396,2,4),(6055,2,5),(5750,2,6),(5856,2,7),(6115,2,8),(5660,2,9),(5656,2,10),(5455,2,11),(5308,2,12),(2913,3,3),(5758,3,4),(5555,3,5),(5592,3,6),(5563,3,7),(5675,3,8),(5386,3,9),(5619,3,10),(5351,3,11),(5198,3,12),(0x3b305,3,17),(0x3e638,3,45),(0xf0fe9,3,53),(2971,4,4),(7514,4,5),(4472,4,6),(5418,4,7),(4932,4,8),(4870,4,9),(5190,4,10),(5269,4,11),(4864,4,12),(3567,5,5),(4449,5,6),(4758,5,7),(3993,5,8),(4710,5,9),(4950,5,10),(5695,5,11),(5096,5,12),(2988,6,6),(6148,6,7),(6303,6,8),(6356,6,9),(5844,6,10),(5445,6,11),(6526,6,12),(2826,7,7),(5858,7,8),(5858,7,9),(5810,7,10),(5623,7,11),(5508,7,12),(3374,8,8),(6036,8,9),(5942,8,10),(5293,8,11),(6364,8,12),(3114,9,9),(5904,9,10),(5569,9,11),(5644,9,12),(2865,10,10),(5449,10,11),(5780,10,12),(2937,11,11),(5783,11,12),(53400,11,43),(0x1ba041,11,44),(0x3fecf,11,57),(2618,12,12),(88310,16,44),(96140,17,29),(0x32f56,17,53),(0x38078,17,57),(0x7c98b,24,35),(0x68909,24,44),(0x27434,24,53),(0x261ee,24,55),(38360,24,57),(7559,25,25),(4495,25,35),(0x54443,25,55),(1659,27,57),(82208,29,29),(0x815ef,29,45),(0x400aa,29,53),(22460,30,44),(0x5331e,31,53),(0x215a0,32,51),(32330,35,43),(0x9df4b,35,47),(0x990ed,35,54),(42495,35,56),(20695,36,43),(0x7dd88,36,44),(0xef5cb,36,46),(0x178e92,36,51),(0x1b6dc8,36,57),(0x635d3,37,57),(45999,39,45),(12538,43,51),(1058,43,52),(10384,43,53),(0x695f5,44,51),(0x6ce9d,44,52),(0xbcdcc,45,48),(0x79e92,45,51),(0xa6c05,45,52),(0x17d317,45,55),(0x8717c,45,57),(0xe35b0,46,48),(0x1e45cb,46,52),(0x489e2,46,54),(0xaa8ae,48,49),(64211,48,53),(0x1248e8,48,57),(0x400b8,49,53),(0x48ad7,50,53),(43252,50,54),(0x230cd,51,51),(0x33eb6,51,53),(0x806bb,51,57),(0x2b82a,52,57),(0x126fe9,53,54),(0x7b8e3,55,56),(33364,56,56),(0x1a440,56,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(54,![29,-7,-40,-2,-37,25,2,10,16,1,1,-4,-15]),(304,![21,-5,-3,-8,-3,-8,-11,-16,14,-36,-16,22,40]),(458,![9,-32,-8,10,40,36,-25,-12,-22,-24,-9,-9,-22]),(131,![21,33,-1,3,-4,3,-13,8,-40,5,-4,22,-1]),(795,![18,-4,-40,-3,-21,21,-6,8,9,-15,19,-23,-7]),(2068,![7,-19,3,-14,12,40,-20,-14,-30,-10,-15,14,0]),(1776,![2,-20,-2,-8,19,-3,29,-15,9,-9,6,2,-40]),(637,![7,-40,20,40,-4,-11,-21,4,17,-32,-3,-4,4])]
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
theorem conclusion : AffineWireTree.Solves t375 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N375

namespace W113Vega13.C08.N376
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t376
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t376.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,91670,0x1101021010011,[.raw 2 0x177ddf5 8 0x136020b04012f02]⟩,⟨2,44949,0x1011010000211,[.raw 2 0x1d77ff5 10 0x12c0209040137020604]⟩,⟨2,0x22349,0x110010000211,[.raw 2 0x35f7ff5 8 0x12d020131020604]⟩,⟨2,11680,0x1001100111200,[.raw 2 0x1f5f57f 8 0x13102012d020604]⟩,⟨2,18358,0x20110101100,[.raw 2 0x3fd775f 10 0x12f020135020c020106]⟩,⟨2,8300,0x10120101100,[.raw 2 0x3ddf75f 8 0x12f020136020b04]⟩,⟨2,48805,0x121001010011,[.raw 2 0x377ddf5 10 0x135020104012f020c04]⟩,⟨2,0x1d2d8,0x1020110101100,[.raw 2 0x1fd775f 10 0x12f020c040135020104]⟩,⟨2,68073,0x1020110101110,[.raw 2 0x1fd7757 21 0x536052e052c05270a240220041404101411013502]⟩,⟨2,63023,0x1121001010011,[.raw 2 0x177ddf5 10 0x135020c020106012f02]⟩,⟨2,0x1a33d,0x110010000112,[.raw 2 0x35f7fd7 21 0x12d02053205310f2e0a24021d0417021402131911]⟩,⟨2,39792,0x1001010110012,[.raw 2 0x1f775f7 22 0x19637019634062b01290a1a78193c1402c50f013202]⟩,⟨2,70710,0x100100111200,[.raw 2 0x37df57f 10 0x13702012c0209020606]⟩,⟨2,65982,0x100100121100,[.raw 2 0x37df75f 21 0x137020a36052f052e052c0220021d0214040d0f11]⟩,⟨2,32782,0x110101001102,[.raw 2 0x35ddf5f 22 0x13202019637019634062b01290a1a78193c1402c50f]⟩,⟨2,52963,0x1001001111002,[.raw 2 0x1f7d57f 27 0x12e02193719344b2d012b012a64240a1f0a1d0a1b0a180a147d17]⟩,⟨2,11875,0x1010010000211,[.raw 2 0x1df7ff5 10 0x12c0201370209020606]⟩,⟨2,4096,0x1001011020011,[.raw 2 0x1f75ff5 21 0x136021e371934012b1620021d02160a14020f3c11]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t376.length) := [(4987,0,0),(11083,0,1),(12435,0,2),(11116,0,3),(11539,0,4),(10053,0,5),(11707,0,6),(10937,0,7),(10326,0,8),(11545,0,9),(10864,0,10),(11661,0,11),(11860,0,12),(5501,1,1),(10967,1,2),(11036,1,3),(11097,1,4),(11057,1,5),(11117,1,6),(10996,1,7),(11051,1,8),(11136,1,9),(11056,1,10),(11099,1,11),(11074,1,12),(0x8a155,1,17),(0xd71ff,1,18),(0x5398b,1,24),(0xa65bb,1,27),(51890,1,36),(0x13be94,1,48),(0x56a1a,1,50),(0xb914b,1,51),(0xe06a2,1,52),(0xf9371,1,54),(4526,2,2),(10969,2,3),(10700,2,4),(12155,2,5),(10460,2,6),(11022,2,7),(12004,2,8),(10844,2,9),(11271,2,10),(10538,2,11),(10051,2,12),(5563,3,3),(11007,3,4),(11156,3,5),(0x69363,3,6),(11063,3,7),(11164,3,8),(10997,3,9),(11085,3,10),(11005,3,11),(0xf2937,3,12),(0x54b8d,3,17),(0x769b9,3,32),(0xd8c63,3,36),(0x5021f,3,37),(0x190845,3,46),(0x1f740,3,50),(7277,3,51),(5348,4,4),(11567,4,5),(10670,4,6),(11226,4,7),(11352,4,8),(10632,4,9),(11179,4,10),(10704,4,11),(10745,4,12),(5093,5,5),(11666,5,6),(10903,5,7),(10403,5,8),(11647,5,9),(10845,5,10),(11636,5,11),(11774,5,12),(5306,6,6),(11222,6,7),(11487,6,8),(10610,6,9),(11187,6,10),(10632,6,11),(10611,6,12),(5472,7,7),(10996,7,8),(11266,7,9),(11037,7,10),(11270,7,11),(11109,7,12),(5302,8,8),(11346,8,9),(10940,8,10),(11429,8,11),(11581,8,12),(5212,9,9),(11177,9,10),(10566,9,11),(10743,9,12),(5515,10,10),(11177,10,11),(11200,10,12),(5322,11,11),(10677,11,12),(5249,12,12),(0x4bbdc,12,54),(0x3f91a3,12,55),(0x7eb67,16,46),(0x376ec,18,44),(0x21577,18,53),(58461,24,35),(80325,24,44),(0x187cf,25,44),(76356,25,46),(0x235ea,25,47),(78579,27,44),(98886,29,29),(0x19dee,29,48),(15162,29,50),(0x74e31,29,51),(19258,29,52),(35982,29,53),(0x3f4ba,30,44),(16316,31,44),(0x7a286,35,46),(0x1697d1,35,54),(0xd0c26,35,55),(0x766c9,36,46),(0x27011,36,55),(63167,39,51),(0x7515d,39,52),(11683,40,46),(8543,42,47),(795,43,52),(0x379cf,44,47),(0x2acb0a,44,52),(0xb627c,44,55),(0xcd7af,45,48),(0x1b20ce,46,47),(0x1dae8b,46,52),(0x1b9dbb,46,54),(0x84166,46,55),(0xbe045,47,47),(73443,48,51),(0x40902,49,52),(90359,49,54),(0xa98fd,50,53),(0x7e469,51,51),(0x2c94d,52,54),(0x3e6e7,52,55),(0x4f643,53,53),(0x2233c1,53,54),(0x1ac34f,53,55),(0x4d92c,54,54),(59735,54,55),(0xc37ea,55,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(635,![33,0,-40,-3,-15,30,-20,4,22,-16,6,-18,-24]),(52477,![2,0,-2,2,3,-2,-1,0,-1,-4,-2,2,3]),(2441,![3,-6,-40,-3,22,-10,17,-18,7,40,-2,22,-9])]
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
theorem conclusion : AffineWireTree.Solves t376 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N376

namespace W113Vega13.C08.N378
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t378
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t378.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x17ef6cf2095f7dc,0x110011000211,[.raw 2 0x35f5ff5 8 0x12d020604013102]⟩,⟨2,0x373e1246b63f876,0x110010000211,[.raw 2 0x35f7ff5 8 0x12d020131020604]⟩,⟨2,0xd692351572d1c8,0x110010000112,[.raw 2 0x35f7fd7 21 0x12d02053205310f2e0a24021d0417021402131911]⟩,⟨2,0x19f423198022d62,0x110101001102,[.raw 2 0x35ddf5f 23 0x132021934012b3222021d021a16190a18021028015013]⟩,⟨2,0x1ac038c0034359e,0x1001100111200,[.raw 2 0x1f5f57f 8 0x13102012d020604]⟩,⟨2,0xfbe4b0b5fccb38,0x10110201100,[.raw 2 0x3dd7f5f 23 0x12f0205370534052e052d0a230219041304110a011413]⟩,⟨2,0x13abf6a7acfb638,0x20110101100,[.raw 2 0x3fd775f 21 0x12f020a370534052e052c021d02140411020d0f11]⟩,⟨2,0x46a012981b6c82,0x121001010011,[.raw 2 0x377ddf5 10 0x135020104012f020c04]⟩,⟨2,0x9895c71b011ec4,0x1001010210011,[.raw 2 0x1f77df5 25 0x1934012b3222021d021a16190a180210280150130136020604]⟩,⟨2,0x18816ea6801ba14,0x1121001010011,[.raw 2 0x177ddf5 21 0xa370534052e052c021d02140411020d0f11012f02]⟩,⟨2,0x211bee7d82cb0e,0x1001001111002,[.raw 2 0x1f7d57f 32 0x12e021936193401962d012b012a019624141f141d0a1b1e180a140a1301c819]⟩,⟨2,0x106ec09b088862e,0x1020110101100,[.raw 2 0x1fd775f 10 0x12f020c040135020104]⟩,⟨2,0x2b35930a7f19ea,0x1101001210011,[.raw 2 0x177ddf5 23 0x5370534052e052d0a230219041304110a011413012f02]⟩,⟨2,0xcedf05499eb8b0,0x120001010011,[.raw 2 0x37fddf5 41 0x1370201af3602de3501963302f73201af2f02c52e02de2c152a1628162602e818141605bc1412951b]⟩,⟨2,0x1566c29128ad9b0,0x110001020011,[.raw 2 0x35fdff5 26 0x13702012a01290128032614210a1f1e1a66180a140a13029815]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t378.length) := [(0x669e03d5ae3e88c,1,16),(0x257323340cef0b4,1,17),(0xa0fbc51ea97c4b4,1,18),(0x42c25be9ea90f8a,1,52),(0x2b14eb7b9436fc,3,15),(0xb13727315fb647c,3,17),(0xe68b7f5f04b9dc,3,26),(0xddc908b000f90,3,30),(0x479bd8be43c576,3,38),(0x2f5d7256df63ee,3,40),(0xfc1db59623dedc,3,43),(0xcdd4324433fdb8c,11,44),(0x2df82f1416c4dcc,14,48),(0x4ae4744f0ef890c,14,55),(0x12beb0baabe99b6,16,44),(0x2d76341183ada40,16,54),(0x404101a4ac82ae,16,55),(0x186f8972d9d9a0c,17,17),(0x1bcb51a2e3467d4,17,24),(0x6d7c10a2422c982,17,49),(0x7a8abdb73cbca3c,17,55),(0x8f7e64a25cb55c,18,29),(0x59b8f9f747f5b7c,18,54),(0x217cdcf76644dbc,18,55),(0x3d5abab5eed3bf2,19,45),(0xe174499c5620a2,19,51),(0x21bca5385269a74,19,52),(0x2f1cfd392456e5e,19,54),(0x5f02d94900b89be,20,48),(0xbd392f98133cb0,21,52),(0x997c97896bf026,22,55),(0x59c97a3ed1d75a2,23,55),(0x16e1046deca5fae,24,44),(0x74f2ce0c1b2fb90,24,46),(0x359225ff26fd378,24,53),(0x58b58853df72630,25,25),(0x4b6711de0d40e4c,25,31),(0x6053e4d6acb489a,25,46),(0x1221a82d3c17ecc,25,47),(0xc0aafbc8d96a18,25,52),(0xb344af418d5e9b8,25,54),(0x5ffe227b9150ff4,26,52),(0x12cfe5afc37efe8,29,29),(0x1f723bca69a30ec,29,48),(0x2c1da42db8861cc,29,52),(0x7a4bfeebe3c406,29,53),(0x1b63b82e871718c,30,44),(0x133c826c323d368,30,46),(0x68bad10c74c7a9a,30,50),(0x4dc2050140ab77e,30,54),(0x2917b1bd7b0d798,31,31),(0x7155e54d6ced1aa,31,54),(0x12ea868d370b764,31,55),(0x4266310ac12f9e,32,51),(0x7dc8f9904f2cd6,33,51),(0x2327fe5d899c786,33,52),(0x7a5f2f679ba7010,33,55),(0xa04a2489d9d648,36,43),(0x1406487f3700b284,36,46),(0x2b39254347e372e,36,50),(0x2f0ea2ab73a083,38,44),(0x34db3b33de24aec,39,51),(0x4de5cc8262852c,40,46),(0xf1e3708a28f70,40,55),(0x8133d42575e7f8,43,51),(0x22c7faeb376c608,44,45),(0x3ca50e982e23e5e,44,48),(0x93d681fadabd6c5,44,51),(0xf58e2f3fba731b5,44,52),(0x12021edf4fc884dd,46,48),(0x55b4004e4171149,46,51),(0x1e90aed17e279216,46,52),(0x45115c9e8b83d97,46,55),(0xb4bd8302a939b24,47,47),(0x967d273a925c014,50,52),(0xadae78007cd06d2,51,54),(0x4d0980e6b0dd3d8,53,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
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
theorem conclusion : AffineWireTree.Solves t378 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N378

namespace W113Vega13.C08.N379
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t379
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t379.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x34f588c,0x110011000211,[.raw 2 0x35f5ff5 8 0x12d020604013102]⟩,⟨2,0x2033c24,0x110010000211,[.raw 2 0x35f7ff5 8 0x12d020131020604]⟩,⟨2,0x932e7c1,0x110010000112,[.raw 2 0x35f7fd7 21 0x12d02053205310f2e0a24021d0417021402131911]⟩,⟨2,0x34f9893,0x1121001010011,[.raw 2 0x177ddf5 10 0x135020c020106012f02]⟩,⟨2,0x70d6870,0x110101001102,[.raw 2 0x35ddf5f 23 0x132021934012b3222021d021a16190a18021028015013]⟩,⟨2,0x31c9d5,0x1001010110012,[.raw 2 0x1f775f7 23 0x1934012b3222021d021a16190a18021028015013013202]⟩,⟨2,0x3555e7a,0x20110101100,[.raw 2 0x3fd775f 10 0x12f020135020c020106]⟩,⟨2,0xe20909,0x1002110101100,[.raw 2 0x1fd775f 8 0x137020135020104]⟩,⟨2,0xa514e89,0x1020110101100,[.raw 2 0x1fd775f 10 0x12f020c040135020104]⟩,⟨2,0x24e076,0x1002110101110,[.raw 2 0x1fd7757 8 0x137020104013502]⟩,⟨2,0x1748694,0x1001010210011,[.raw 2 0x1f77df5 25 0x1934012b3222021d021a16190a180210280150130136020604]⟩,⟨2,0x5a05277,0x1001100111200,[.raw 2 0x1f5f57f 8 0x13102012d020604]⟩,⟨2,0x484a52e,0x1001011210001,[.raw 2 0x1f75dfd 39 0x2ac37643602c53501c8334b32642e642c062b0b264b2503c22403a419281106d21b0136020104]⟩,⟨2,0x32715e2,0x1001011210011,[.raw 2 0x1f75df5 26 0x12901260a210a1e141a40190a170a150a130a0d01d215013602]⟩,⟨2,0x9b3e63,0x1001010101112,[.raw 2 0x1f77757 14 0x137012e012d0201080135022404]⟩,⟨2,0x12e65c6,0x121001010011,[.raw 2 0x377ddf5 10 0x135020104012f020c04]⟩,⟨2,0x34eb3f1,0x112001010011,[.raw 2 0x35fddf5 8 0x135020104013702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t379.length) := [(49412,0,0),(97968,0,1),(96435,0,2),(97353,0,3),(98013,0,4),(96095,0,5),(96632,0,6),(95426,0,7),(97940,0,8),(95705,0,9),(96929,0,10),(98105,0,11),(97362,0,12),(47845,1,1),(96659,1,2),(97817,1,3),(97395,1,4),(97751,1,5),(96760,1,6),(97162,1,7),(95941,1,8),(97364,1,9),(96855,1,10),(0xd5e438ef,1,11),(97524,1,12),(0x18832f04,1,25),(0x586c4089,1,36),(0x700c3f7,1,37),(0x66dc751,1,45),(0x7f7b10b9,1,48),(0x1b87751d,1,51),(0x7ca7451d,1,52),(0x3ed2fff1,1,55),(48394,2,2),(97461,2,3),(97188,2,4),(97446,2,5),(98433,2,6),(97781,2,7),(97241,2,8),(98154,2,9),(97040,2,10),(96526,2,11),(96759,2,12),(48223,3,3),(96882,3,4),(96720,3,5),(96754,3,6),(97031,3,7),(97352,3,8),(96500,3,9),(97554,3,10),(97767,3,11),(0x7a1d8e8c,3,12),(0xe7aed69,3,17),(0x1ccfde11,3,24),(0x17cbe185,3,29),(0xa19b210,3,52),(0x5db72a0d,3,54),(0x1dab4658,3,55),(48331,4,4),(97461,4,5),(95815,4,6),(97131,4,7),(96994,4,8),(95920,4,9),(97272,4,10),(96980,4,11),(97443,4,12),(47792,5,5),(98701,5,6),(97261,5,7),(98171,5,8),(98300,5,9),(97670,5,10),(97908,5,11),(96103,5,12),(47746,6,6),(97950,6,7),(95242,6,8),(96611,6,9),(97295,6,10),(97309,6,11),(98654,6,12),(48945,7,7),(97418,7,8),(98773,7,9),(97133,7,10),(96637,7,11),(96822,7,12),(47949,8,8),(96969,8,9),(96935,8,10),(96371,8,11),(97676,8,12),(48777,9,9),(97370,9,10),(95892,9,11),(97199,9,12),(48408,10,10),(96844,10,11),(97541,10,12),(48753,11,11),(98079,11,12),(0x38a3bdda,11,44),(47934,12,12),(0x660c8a3c,12,54),(0x262618bc,13,46),(0x1b81fc4,13,54),(0x3354e4d,14,35),(0x201a2e8,14,47),(0x12990dc3,16,46),(0xd54f66f,16,54),(0x1efb522,17,35),(0x367b91,17,43),(0x35c7309,17,53),(0x380da1a,17,54),(0x310e896,19,53),(0x1112ec87,24,44),(0x1a10bb6a,24,54),(0x1b7a28a1,25,44),(0xff67fcd,25,46),(0x4559def,29,51),(0xe0104ab,29,53),(0x6073915,29,54),(0xc94aef2,32,54),(0x1d2147,35,45),(0x156f162,35,52),(0xa60266bd,35,55),(0x6304cddf,36,45),(0x4ce2ec2b,36,46),(0xcbd4bd7,36,51),(0x2a8245f9,36,54),(0x4e26afa,39,52),(0x4961964,43,46),(0xde7473,43,52),(0x1e80682,43,54),(0x19ee0e47,44,45),(0x49a8186e,44,48),(0x2968dd77,44,51),(0x2c7bc76f,44,52),(0x48c8925d,45,48),(0x3fd3ce9a,45,53),(0x70a89eaf,46,48),(0x2d40774d,46,52),(0x1dc1c4f1,48,50),(0x19beabd,48,51),(0x4467cbd4,48,54),(0xe2134ac,49,52),(0x715603b,51,52),(0xc485f0,51,53),(0x432e2f1,52,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x49e6f5c,![2,0,-3,0,-3,2,2,2,2,0,0,-3,-4]),(51902,![39,-33,-5,-18,1,-40,-5,3,-29,4,27,39,-36]),(0x810db,![25,0,-37,0,-25,26,30,16,4,-40,3,-10,-16]),(14369,![40,4,-20,5,28,-27,-23,-32,23,-15,-6,2,-11]),(0x1da30e9,![2,-2,1,0,0,4,-4,-1,-4,-2,-1,1,1]),(0x3ae83,![16,-19,10,-5,-3,38,-40,-13,-38,-18,-8,13,5]),(0x5807c9b,![1,1,-1,-1,0,-1,2,0,-3,1,2,4,-3]),(0x28b08,![4,3,-6,-6,-20,22,40,18,-12,-15,7,-13,-31]),(0x1aa65,![36,0,-15,5,0,-2,7,-26,-18,-40,2,39,10]),(0x10f817,![2,-19,13,3,-28,40,-38,23,-40,-16,-1,-17,36]),(0x119f4c,![12,-40,-27,34,23,10,20,-7,-14,25,-17,-15,5])]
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
theorem conclusion : AffineWireTree.Solves t379 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N379

namespace W113Vega13.C08.N384
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t384
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t384.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x7853be311d268845ea92f6,0x11011000012,[.raw 2 0x3d75ff7 30 0x13902323532333232192c0b2b012a32220a161413141246113c1001e119]⟩,⟨2,0x64b8c511d761c2b4c91914,0x12011000011,[.raw 2 0x3df5ff5 28 0x139022d37323405333231022b6422041d021a02184011041001a017]⟩,⟨2,0x8c4c8390b63982dc7b7762,0x10110201100,[.raw 2 0x3dd7f5f 23 0x12f020a38052d052c2823021d02190a130411020d2813]⟩,⟨2,0x65a3c855f04401748202cc,0x1021011000011,[.raw 2 0x1f75ff5 28 0x136023237323405333731022b6e224220041d021a0210020f01aa17]⟩,⟨2,0x723dcdf0a2017435304fd8,0x1120100111100,[.raw 2 0x17df55f 32 0x5383c344131052e0f2c022b3220021d021302121810060f5a0c01821b013902]⟩,⟨2,0x14b30b9a3e1a8764ca2babc,0x110010000211,[.raw 2 0x35f7ff5 30 0x12d025039553650355a31032b042122200219021802170215441101b419]⟩,⟨2,0x1f0c29c6509ee3c4d03394,0x1101001210011,[.raw 2 0x177ddf5 23 0xa38052d052c2823021d02190a130411020d2813012f02]⟩,⟨2,0x12d56afb5e2f5ded4276a2,0x120100111100,[.raw 2 0x37df55f 28 0x3237323405333731022b6e224220041d021a0210020f01aa17013602]⟩,⟨2,0x37f092979c9430340da808,0x111021010001,[.raw 2 0x357ddfd 13 0x1939012b0126320b1909013502]⟩,⟨2,0x2939c7c50a06ccf3e18334,0x1001001112001,[.raw 2 0x1f7d5fd 6 0x12e02013702]⟩,⟨2,0x5b05adc1f7e886b491a186,0x1101001011012,[.raw 2 0x177dd77 11 0x13802192f012b012a1907]⟩,⟨2,0xfbee8e1e2b0f4ea5cc360,0x1001010110012,[.raw 2 0x1f775f7 25 0x143719341431012b3222021d021a1e19021802105015013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t384.length) := [(0x1288955026f212aa1d0dde,3,38),(0x69d765574fd978abe57a4,3,40),(0xf2f6a678bf21afd8c7dffe,13,46),(0x42c484dd9f1e1166d01a08,13,56),(0x62092c6156ade6721c0876,14,44),(0x6780a706c247a9bcd9e92c,14,56),(0x40712c6cd1c05841b0135c,15,32),(0x564646a3de3ebbd70da8c2,15,56),(0xada1117757c230b862de84,16,16),(0x35ab9802676604081e0ec4,16,32),(0x294022c26194dc30a4e550,16,43),(0x4c3d3aa2796ea4de1390e4,16,56),(0xb8ee928d60542a69b5a7b0,17,19),(0x565a748e894502ca176d4,17,29),(0x42c378530a13a1a160fcc,17,32),(0xbbe73a2f4de82a9efd53e8,18,56),(0x3aefeca31ff389795df3128,20,36),(0x8c98f3f031639bedfb8f38,20,44),(0x43017b09caa9be0c2f8818,20,55),(0x4b40e009de845eb9ae92a,21,45),(0xf13aff69eb6c76d45954d2,21,57),(0xb25c429c118d7cfc4ffa14,22,45),(0x51f03b6450b6f576e0e2dc,22,51),(0x2ac7009ce3ac6365824f082,22,53),(0xe720cfcb96e0bc5a4c6dc8,22,55),(0x3d45d1162f5a7cb235f96c,23,29),(0x1a05a255165b22ce4f54754,23,34),(0x7fbf99ad216f4775951fa4,23,35),(0x8ff3f225fc1ffd47b6a830,23,52),(0x21a45fcb259718918d592,24,43),(0xfedbd4cdd4fdf03ce646,24,49),(0x50b525fe248f79b9037490,25,29),(0x2867492ecf7b6de5f9ace3c,25,34),(0x4a963fa5e57731438e57e,25,43),(0x2c81d72080bd707d8239b76,25,49),(0x2854ece31a48eb0bd36b2,26,43),(0xf03fd524936b4e99d1ed70,26,56),(0xa9408a076ad5ad8c258e2e,27,49),(0x2606234923085c4923daa2,28,53),(0x567088eebe91aa86a1b764,28,56),(0x134f32ef82ac634a6aff124,29,31),(0x15eaf7907c4b8c318cd6a6,29,42),(0x4d86fc483cf609857f44b6,29,53),(0xd26ee40beb485dfa13ca6,30,43),(0x2d108a5990f284cfab0e02,30,56),(0x247fa03b2870ebd93e05fe8,31,35),(0xbc336a1b471c858aade0ec,32,32),(0x2478e2c9156ec180dbcbe,32,38),(0xeaaf5bca956dfa4666e88,32,40),(0x71bfe3e0658d1bba7d1b6,32,41),(0x7a54d5c1d9a1317e74676a,32,56),(0x111ed19bfa9218808beaeb8,33,45),(0x35a9d19f34934738e72916,33,56),(0x6c86638bb398c9f0e6512,34,41),(0x6ad50da1acf1da53d1f86,34,43),(0x2a3eb8e9e07363f2710772,35,38),(0x65149b47f4d6972236e84,35,40),(0x53012b5f099810acebec94,35,42),(0x13e099a8793ab747961458,38,44),(0x1a07e82684dbe9c9beb00b,38,47),(0x5f8e5e5cdd22fa782c5c6a,38,49),(0x2cad48744066740a68269c,38,53),(0xb489cea5e235923e7d1d6,38,55),(0x3a1f19d1688840ebf3359d,38,57),(0xb10bfd32173f775e1999,40,43),(0x35d0b4952727be9701c85f,40,44),(0x8127982a6a81955078e78,40,47),(0x14f74c9a6449f81178a8ed,40,52),(0x18206ddf58499c5251f151,40,55),(0x1d91d68af09b76a4e5d50f,40,57),(0x3cac7287c1d614791df17,41,43),(0x8755f3865a637d3590589,41,49),(0x38ebe07034c80bf6c256bd,42,45),(0x1fc88d48923b5e927e7107,42,53),(0xb52793c195be6d82ecc7c,42,57),(0x1cae1eac15ee54eda0ae9,43,43),(0x48568d1833fa310b0fc7c0,43,51),(0x1257c9438f2dc43c0cd02fb,44,44),(0xbcfc6052406be78efce8e5,54,57),(0x1523a1bc881b436dc3cc2b4,57,57)]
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
theorem conclusion : AffineWireTree.Solves t384 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N384

namespace W113Vega13.C08.N385
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t385
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t385.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 7 → CachedRows.Data := ![⟨2,0x25561,0x2011011000011,[.raw 2 0x3d75ff5 6 0x13602013902]⟩,⟨2,0x3edde,0x1101001210011,[.raw 2 0x177ddf5 23 0xa38052d052c2823021d02190a130411020d2813012f02]⟩,⟨2,78981,0x2100100111100,[.raw 2 0x37df55f 6 0x13902013602]⟩,⟨2,0x484e1,0x110010000211,[.raw 2 0x35f7ff5 8 0x12d020131020604]⟩,⟨2,57348,0x10110201100,[.raw 2 0x3dd7f5f 23 0x12f020a38052d052c2823021d02190a130411020d2813]⟩,⟨2,22803,0x120100111100,[.raw 2 0x37df55f 31 0x53950374b3405335031032b01aa226420061d021a0216040f028419013602]⟩,⟨2,0x20c84,0x110101001102,[.raw 2 0x35ddf5f 25 0x13202143719341431012b3222021d021a1e19021802105015]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t385.length) := [(5585,0,0),(11418,0,1),(10887,0,2),(10110,0,3),(10740,0,4),(11327,0,5),(10906,0,6),(10799,0,7),(10734,0,8),(10169,0,9),(9779,0,10),(11222,0,11),(10734,0,12),(5748,1,1),(11015,1,2),(9090,1,3),(10120,1,4),(11773,1,5),(11382,1,6),(11139,1,7),(10380,1,8),(9885,1,9),(9733,1,10),(11062,1,11),(10478,1,12),(0x107f9e,1,52),(5618,2,2),(10652,2,3),(9946,2,4),(10897,2,5),(11314,2,6),(10488,2,7),(10825,2,8),(10955,2,9),(10350,2,10),(11846,2,11),(11081,2,12),(5890,3,3),(11663,3,4),(9749,3,5),(9567,3,6),(11120,3,7),(11654,3,8),(11604,3,9),(13511,3,10),(8963,3,11),(10471,3,12),(6499,4,4),(10627,4,5),(9372,4,6),(11044,4,7),(10987,4,8),(10599,4,9),(11713,4,10),(9234,4,11),(10327,4,12),(5864,5,5),(11128,5,6),(10734,5,7),(10668,5,8),(9959,5,9),(9156,5,10),(11583,5,11),(10791,5,12),(5859,6,6),(11240,6,7),(10722,6,8),(10609,6,9),(10583,6,10),(10976,6,11),(10859,6,12),(0xe7845,6,29),(0xd7d6b,6,35),(87848,6,56),(5558,7,7),(10380,7,8),(11007,7,9),(10906,7,10),(10424,7,11),(10905,7,12),(5372,8,8),(11253,8,9),(10995,8,10),(11427,8,11),(10977,8,12),(5853,9,9),(12586,9,10),(10025,9,11),(10894,9,12),(6632,10,10),(9587,10,11),(11221,10,12),(6114,11,11),(10739,11,12),(0x1557e7,11,29),(0x75882,11,56),(5368,12,12),(914,13,43),(0x3d907,13,46),(0x213c5,13,47),(32448,13,51),(0x22256,13,53),(0x29237,14,29),(0x35dd1,14,35),(0x6a6a9,17,35),(76803,17,55),(20653,17,56),(73025,18,44),(0xc6b58,19,56),(0x67c8c,25,29),(49336,25,35),(1662,25,43),(0x4a8d7,25,44),(85507,25,46),(0x21333,25,53),(0x432a3,25,56),(0x629c5,27,35),(38244,29,30),(0x3cdfc,29,32),(17611,29,35),(0xd5b1d,29,36),(67591,29,37),(0x8e5bc,29,45),(0x94e36,29,50),(43937,29,51),(0x634d9,29,54),(0x422ab,32,49),(0x49b91,32,51),(0x660d2,32,53),(12578,32,55),(0x493281,35,36),(34483,35,42),(0x5dfaf,35,53),(0x1e029b,35,54),(0x7a2cc,35,56),(53190,36,43),(0xa18c8,36,44),(0x29052,36,45),(42419,37,43),(0x867fd,37,44),(27509,37,49),(0x7999a,37,55),(0xebd12,39,52),(0x18dbf,39,54),(12864,42,44),(899,42,55),(10745,42,56),(27059,43,51),(60364,43,52),(11030,43,54),(0x2ea38,44,45),(0x184957,44,51),(0x33335,44,52),(0x6c24d,44,53),(0x797a4,45,45),(0x88991,45,53),(0x252eb9,45,56),(0x270e4,45,57),(0xded51,46,55),(0x42b1c,47,54),(14306,48,49),(0x7d761,49,54),(0x65571,49,55),(0x16a455,50,55),(0xde9b0,50,56),(0x76b73,52,53),(0x367d3,53,55),(0xc95c4,54,54),(0xd602b,56,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(16506,![3,0,-1,-1,-4,2,-2,-3,1,-2,0,4,2]),(5,![23,26,-18,-35,26,33,2,13,-23,-36,-40,-13,-15]),(857,![12,22,19,-38,-40,19,20,-7,-1,-16,-40,40,4]),(1993,![7,-16,0,4,30,12,-40,-24,20,-18,-24,21,-6]),(4746,![18,-13,-13,-5,12,19,7,2,-40,-5,1,3,-14]),(383,![3,-16,8,-40,-9,8,-15,11,15,-16,17,-24,-17])]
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
theorem conclusion : AffineWireTree.Solves t385 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N385

namespace W113Vega13.C08.N387
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t387
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t387.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x66fa328a6ed6d76eb816,0x11021000011,[.raw 2 0x3d7dff5 13 0x139021935012b0126320b1909]⟩,⟨2,0x2029855be39a6de93ecc4,0x21011000011,[.raw 2 0x3f75ff5 23 0x1390219341e31052c012b162002120c10020d280c3713]⟩,⟨2,0x1aa5e3218e999901dccbc,0x12011000011,[.raw 2 0x3df5ff5 28 0x139022d37323405333231022b6422041d021a02184011041001a017]⟩,⟨2,0x634503f598d780ebe5a1e,0x110010000211,[.raw 2 0x35f7ff5 30 0x12d025039553650355a31032b042122200219021802170215441101b419]⟩,⟨2,0x1ee9510c3600ca784c656,0x1000120101110,[.raw 2 0x1fdf757 13 0x135021939012b0126320b1909]⟩,⟨2,0x1610070c0eedad08eb876,0x1021011000011,[.raw 2 0x1f75ff5 28 0x136023237323405333731022b6e224220041d021a0210020f01aa17]⟩,⟨2,0xad1bbead767d657a29d2,0x10110200110,[.raw 2 0x3dd7fd7 10 0x138020104012e020b04]⟩,⟨2,0x56958445861634dd28aa,0x1120100111100,[.raw 2 0x17df55f 23 0x19341e31052c012b162002120c10020d280c3713013902]⟩,⟨2,0xc1fd3966e23f56dbf088,0x1100120111100,[.raw 2 0x17df55f 13 0x1935012b0126320b1909013902]⟩,⟨2,0xabe79eddb62f00746aa8,0x1001010110012,[.raw 2 0x1f775f7 25 0x143719341431012b3222021d021a1e19021802105015013202]⟩,⟨2,0x97864bd4bd81f54f7c84,0x111021010001,[.raw 2 0x357ddfd 13 0x1939012b0126320b1909013502]⟩,⟨2,0x165b0bae682763d8c91c0,0x111201010001,[.raw 2 0x357ddfd 23 0x1939193819341932022b012801261e1d14116413013502]⟩,⟨2,0x340d82f8ee1c579fe380,0x1001001112001,[.raw 2 0x1f7d5fd 6 0x12e02013702]⟩,⟨2,0xb6ca7486a5f959817d9a,0x1001021110001,[.raw 2 0x1f7d5fd 19 0x193819361933012b01281e1914114b0f013702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t387.length) := [(0x60a89cf6997d6d09d8a20,1,14),(0x107d726a5283a123cc38,3,41),(0xbcfd60781a3429468b0,3,42),(0x167e792f9bbc1205597ac,13,29),(0x588086e3138cadcc855cc,13,35),(0xaaad7d93329859a410d2e,13,44),(0xbaa04bb6cfc25c031b838,13,46),(0x84aa176664ef61442ec6,13,53),(0x628058009da31c8870a14,14,35),(0x16ecf3046f3aa2a6456cb0,16,36),(0x1440cea5cff152920854c,17,17),(0x3f8b3b3223e1b9e8a37ac,17,29),(0x117ae17794575f83d34e2,17,45),(0x3fa4af24cef4df5edfb38,17,49),(0x450368fdec9c42fee22ce,18,51),(0x30d6bcab38c816b5dac0,19,29),(0x3a1a420c7b36018e0cce,19,43),(0x1d1a9e087e43fb044d8c4,19,51),(0xd9eebb6ca86024a1ba08,19,52),(0xa1ff96a2f2b8bee25a014,20,36),(0x1ec7dacea24e03beaedf2,20,55),(0x54cebadb5ba4263f7336,20,57),(0xa13363942bd653eb0786,21,44),(0x930d6b02d51890ac850b4,22,51),(0x33332d00fa910877a6d3e,22,53),(0x3270099df3112d55f0bec,23,57),(0x37890aeec0bd7364a2750,24,55),(0x55dfb1709a775a32c9c8e,24,57),(0x2ab33b6afdf3c69898a74,25,29),(0xdea68170577f92582fee8,25,35),(0x4527ea1c00e01b90fb68,25,43),(0x25c66b8d6b9d03271c9e,25,44),(0x1b78e1e4548fce54900e0a,25,49),(0x13386b8ca916a9c84cde,26,45),(0x746c059707a3c7137bd2e,26,55),(0x2a947f3f45842252a08,27,29),(0x1d994c38bb1017653d8,28,36),(0x69642a22e08a79e321010,29,31),(0x2826bad8578c87172c1a,29,41),(0x8283062f8ba09f2b1bb02,30,44),(0x71e80aeba5db3615b9f4c,30,46),(0xdb387cff8ebeb2cb20c7c,31,35),(0x19c0493a0185110c50a18,31,52),(0x2ab33b6afdf3c69898a74,32,32),(0x2a2b4950f27336ae235fc,33,45),(0x126c535245972abc074c6,33,51),(0x9919ac1b32b0d1aaa8f0,33,55),(0x42166524d91eb36487d6,34,40),(0x12ee101314e73a52fbc,35,38),(0x23fa3bcd2279cfe43752e,35,41),(0x8c0468c244e39562bf14,35,43),(0x26722905a1bb2ff0372b4,36,43),(0x1127ccb77e369cc23e73,38,44),(0x9a49a8cd3de519e26da0,38,46),(0x3bd940e3b02d910e9680,38,49),(0xa3f32fdd297316aca80d,38,53),(0xa9478bdbf4ead8f7df80,38,55),(0x636ef8df452f01574f5,40,43),(0x4a9a4fbd3966272bfad,40,46),(0x181e2d8e091bdc01e927,40,53),(0x6421d5979392f468818a,41,55),(0x44dd2d7e3521eb8939cd,41,57),(0x765a67534c643be92ed9,42,52),(0x588c7f2fec74dffdfc49,42,55),(0x47f1d25d2282f11cb07e,42,57),(0x2be067f1b9fb026f6c5,43,43),(0x1444992dc68522a38639,43,45),(0xef903bef1497891275ba,43,51),(0xe6b109468026322f7437,43,52),(0x82064a91a253d2bca6d3,43,55),(0x4a72a66b1c484c727462,43,56),(0xb68fa39dd9aa08bc796,43,57),(0x2a81972d7c020eefca02f,44,54),(0x173eba22c42ceaec12e1c,45,46),(0xa7e18997d7b8f4e73206,45,49),(0x63bd79b00775b581caaa9,47,56),(0x16eae045c8f18392285cb,54,57),(0x121b5c7824e9abc8f783ff,57,57)]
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
theorem conclusion : AffineWireTree.Solves t387 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N387

namespace W113Vega13.C08.N389
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t389
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t389.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x7f92d7fb256e4366744,0x110010000211,[.raw 2 0x35f7ff5 8 0x12d020131020604]⟩,⟨2,0x826d3046f35594bf7cc,0x110010000112,[.raw 2 0x35f7fd7 19 0x12d02053a05320a2e021d041702140213140f]⟩,⟨2,0x483110cf28d8afc3be,0x2011011000011,[.raw 2 0x3d75ff5 6 0x13602013902]⟩,⟨2,0x17bf13400e83a57c28e,0x1021011000011,[.raw 2 0x1f75ff5 31 0x13602053950374b3405335031032b01aa226420061d021a0216040f028419]⟩,⟨2,0x4d8e2a89cf33b527252,0x1000100121100,[.raw 2 0x1fdf75f 19 0x13a02053305300a23041d02190218020d0a0f]⟩,⟨2,0x44efdbe076b57f516c0,0x2000100111100,[.raw 2 0x3fdf55f 8 0x13a020136020b04]⟩,⟨2,0x189bb257daf8ea5d288,0x2100100111100,[.raw 2 0x37df55f 6 0x13902013602]⟩,⟨2,0x5beac965d1f40a8db30,0x1020010101110,[.raw 2 0x1ff7757 27 0x13a01370136022308193819361933012b01261e1d0a120a114b11]⟩,⟨2,0x17b864ee4bcf9bfc8bc,0x1001010110012,[.raw 2 0x1f775f7 26 0x143a14372d34012b5a220a1d0a1a2e190a180210018c15013202]⟩,⟨2,0x1e63b88c70c01d6a4cc,0x10110200110,[.raw 2 0x3dd7fd7 10 0x138020104012e020b04]⟩,⟨2,0x191054f11b95ce18eb8,0x120100111100,[.raw 2 0x37df55f 31 0x53950374b3405335031032b01aa226420061d021a0216040f028419013602]⟩,⟨2,0x105db75169f72781868,0x1101001211001,[.raw 2 0x177dd7d 10 0x12e020b040138020104]⟩,⟨2,0x30665029e9fea3a81be,0x111201010001,[.raw 2 0x357ddfd 21 0x193819361933012b01261e1d0a120a114b11013502]⟩,⟨2,0x18e0c253e628d715e28,0x1001021110001,[.raw 2 0x1f7d5fd 21 0x193819361933012b01261e190a120a114b11013702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t389.length) := [(0xe8debbdc83ec038240,1,14),(0x8072f3138f2f6459138,1,17),(0xca186246f406555a6,3,43),(0xbad4c49ed1a688553f4,13,46),(0x1353895bdf3b7f8d846c,13,53),(0x3ce02a41fb7f2ab7fa4c,14,35),(0x528ced469ba3039b33e,14,53),(0x114f84a35ae0e2974be4,14,54),(0x266c6bf1661e845aca50,16,35),(0xc764c0a412666185fa,16,51),(0x13b2c54177c9b085ff16,16,58),(0x8b581a5721d28f804c,17,17),(0x4d71cf51de5d9d2b944,17,49),(0x2caf1d040bb222ef5d8,18,35),(0x1c435b1c38e0b308658,18,58),(0x32e46f4baf09e400e00,19,35),(0x168d6a6458f73fbc08c,20,48),(0xfb25ed17be418da63d4,20,55),(0x1a257c251701ebf62b6c,21,55),(0xc23c5419d26b3af9030,23,55),(0x34ab1f860862021a6d4,24,54),(0x50b30ea878a211c4d06,24,56),(0x229cf390d23b8b3c71c,24,58),(0x63f33c5e436a5748e44,25,25),(0xfc8ac77c97b3bd5dd7a,25,29),(0x1639506b148b470a1094,25,35),(0x3d1cbc7e95dfd644c6,25,43),(0x175a7e00aa64cd2e1c5c,25,46),(0x2940882277b35b754de8,25,47),(0x125d42dd956347080884,25,54),(0x136fd510519e764cd37a,25,58),(0x8f922d5c9719b2fcefe,29,29),(0x1d023457b48258fea62,29,36),(0x83ccbf227de1bc4773b,29,37),(0x2bad1acb55a384a623,29,38),(0x98fdd85ca2ac466880,29,40),(0x624d1e8aed1d5b42793,29,48),(0x1692ad02556fdd3125f9,29,51),(0xdb9795f56c298abaee,29,56),(0x48956b2dd4ca68892be,30,54),(0x11965d333c20a73d70c,30,55),(0x14fa444ae50455141720,30,58),(0x7b72598e4bcb28afef0,31,35),(0x69f9ed3710457cfb004,31,55),(0x3e515aed8e47f6085d0,32,55),(0xabf4f6da8a16e086440,33,55),(0x220a24a14b0062bedbc,35,40),(0x9c5292937f24df5800,35,42),(0x23bdf2ada1057caf510,35,43),(0x1eaf3f1d16becf419c1c,35,57),(0x2529d3abc19b5101122,36,43),(0x3e5855ad7d1dafc204,38,53),(0x13fc7393a3a80e9232b,38,54),(0x443f5fd4b0e01a1a,38,56),(0x8f6add5d8a189c2ba,40,43),(0x5024dc64053fb5313f8,40,46),(0x68d984ee174f418fa4,40,47),(0x36ade8a26da210c2cdd,40,55),(0x190bb1fbcc357bd09e,40,58),(0x199975a13c1b3e4eb8d,41,55),(0x46e0127a27ff986fd,43,43),(0x21b08a66767bd6ef147,43,52),(0x1554c67282ef6557033,43,55),(0x1a6a89f836736c087051,44,52),(0x68f81334e7183d4232f,44,53),(0x20a22c186fdf0c8898d6,45,50),(0x664df0d815b6496990a,45,52),(0xa489d617eb88475661c,46,51),(0x17544aa4da18aee759c2,46,56),(0x15688d1c3cf90dac6d3a,47,47),(0x1ad1dc6d0a0c63ac6016,47,56),(0x1c463a0de2227b96df5,48,54),(0x386189fade6a1f5615e,50,50),(0x82886cab92aaa1ef9c3,50,51),(0xb2437332bab7e0bf71d,51,54),(0x16597ae21ce7f7ba62b,51,58),(0x137aee9c66b6d29b12c6,52,53),(0x7a5d7de2bd7642c644a,54,54)]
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
theorem conclusion : AffineWireTree.Solves t389 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N389

namespace W113Vega13.C08.N391
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t391
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t391.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x3e35713,0x2011011000011,[.raw 2 0x3d75ff5 6 0x13602013902]⟩,⟨2,0xc239709,0x110010000211,[.raw 2 0x35f7ff5 8 0x12d020131020604]⟩,⟨2,0x1a36851,0x2100100111100,[.raw 2 0x37df55f 6 0x13902013602]⟩,⟨2,0xa46f1f2,0x110010000112,[.raw 2 0x35f7fd7 21 0x12d02053205310f2e0a24021d0417021402131911]⟩,⟨2,0x232442c,0x1002100111100,[.raw 2 0x1fdf55f 6 0x13102013a02]⟩,⟨2,0x2c089eb,0x20110101100,[.raw 2 0x3fd775f 8 0x12f02013b020c04]⟩,⟨2,0x2f6f973,0x1020110101100,[.raw 2 0x1fd775f 8 0x12f020c04013b02]⟩,⟨2,0x1005a2b,0x1101001211001,[.raw 2 0x177dd7d 10 0x12e020b040138020104]⟩,⟨2,0x857bb77,0x1001010110012,[.raw 2 0x1f775f7 23 0x1934012b3222021d021a16190a18021028015013013202]⟩,⟨2,0x1dc7f94,0x121001010011,[.raw 2 0x377ddf5 8 0x13b02012f020c04]⟩,⟨2,0xa492b7f,0x1121001010011,[.raw 2 0x177ddf5 8 0x13b020c04012f02]⟩,⟨2,0x1709f4c,0x111001020011,[.raw 2 0x357dff5 11 0x13b021935012b01261907]⟩,⟨2,0xd15a16,0x1101001211011,[.raw 2 0x177dd75 10 0x12e020b020106013802]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t391.length) := [(0x75a55,0,0),(0xeb46d,0,1),(0xeb542,0,2),(0xeb449,0,3),(0xeb421,0,4),(0xeb420,0,5),(0xeb544,0,6),(0xeb527,0,7),(0xeb438,0,8),(0xeb4c0,0,9),(0xeb44f,0,10),(0xeb33a,0,11),(0xeb317,0,12),(0x75a47,1,1),(0xeb47d,1,2),(0xeb474,1,3),(0xeb47e,1,4),(0xeb45f,1,5),(0xeb3cb,1,6),(0xeb440,1,7),(0xeb46f,1,8),(0xeb43f,1,9),(0xeb47a,1,10),(0xeb4a3,1,11),(0xeb51a,1,12),(0x6b6d3ce,1,17),(0x18e382d,1,50),(0x120998a51,1,58),(0x75846,2,2),(0xeb4a9,2,3),(0xeb47b,2,4),(0xeb563,2,5),(0xeb100,2,6),(0xeb295,2,7),(0xeb506,2,8),(0xeb1d5,2,9),(0xeb5e1,2,10),(0xeb7e6,2,11),(0xeb7f3,2,12),(0x75a33,3,3),(0xeb476,3,4),(0xeb452,3,5),(0xeb4c3,3,6),(0xeb49c,3,7),(0xeb461,3,8),(0xeb4c4,3,9),(0xeb45a,3,10),(0xeb42f,3,11),(0xeb42a,3,12),(0x65f9a2f5,3,46),(0x75a44,4,4),(0xeb42b,4,5),(0xeb423,4,6),(0xeb3fc,4,7),(0xeb46d,4,8),(0xeb491,4,9),(0xeb498,4,10),(0xeb507,4,11),(0xeb520,4,12),(0x75a39,5,5),(0xeb5ed,5,6),(0xeb560,5,7),(0xeb43e,5,8),(0xeb543,5,9),(0xeb41e,5,10),(0xeb31e,5,11),(0xeb2cf,5,12),(0x75912,6,6),(0xeb3b9,6,7),(0xeb51b,6,8),(0xeb204,6,9),(0xeb5af,6,10),(0xeb63a,6,11),(0xeb61b,6,12),(0x75a1b,7,7),(0xeb4e9,7,8),(0xeb338,7,9),(0xeb508,7,10),(0xeb4f1,7,11),(0xeb4b6,7,12),(0x75a31,8,8),(0xeb4dc,8,9),(0xeb43e,8,10),(0xeb400,8,11),(0xeb3ca,8,12),(0x75961,9,9),(0xeb563,9,10),(0xeb6cc,9,11),(0xeb6f4,9,12),(0x2c08a78c,9,54),(0x759d9,10,10),(0xeb32b,10,11),(0xeb31e,10,12),(0x75966,11,11),(0xeb33d,11,12),(0x5d0fbc3d,11,44),(0x759df,12,12),(0x8574696,13,44),(0x466a1c60,13,46),(0x40e39af,14,44),(0xa035665,14,53),(0x186d9909,16,53),(0x16040f7d,17,35),(0x2295ee9,17,46),(0xfb10671,17,55),(0x1123a1d7,17,59),(0x3c4eb5e,18,46),(0x6f8cab8,18,53),(0x6eead68,19,46),(0x288a812,19,53),(0x1c8be07,19,55),(0x85b097,22,53),(0x19059ffb,24,35),(0x14104cae,25,29),(0xc0a3153,25,35),(0x12aaa7c9,25,44),(0x42acd03,25,46),(0x1995b09c,25,49),(0xa66545a,25,51),(0x9d9bf1c,25,56),(0x10acbe41,29,36),(0x1073cf64,29,46),(0x1c8ae975,29,52),(0x1d96df96,29,55),(0x56827417,29,57),(0xc5ece79,29,59),(0xb6be2ff,35,35),(0x378ea785,35,45),(0x5c9f2dbb,35,51),(0x504f0e2,35,52),(0x465ba171,35,53),(0x27ede40f,35,56),(0xcfccdc60,35,57),(0x26687bc1,36,44),(0x4a48158d,36,49),(0x68958ede,36,51),(0xbf7f12,38,44),(0x5b40322,39,54),(0x1e0b6bd,43,50),(0x3165875,43,52),(0x14003fa,43,57),(0x9a4fd1d,44,45),(0x1db9b5fd,44,51),(0x10acd93b,44,52),(0x35de780b,44,55),(0xba0d04f,44,58),(0x8bafec3,46,46),(0x2b7144e1,46,52),(0x385227f7,46,53),(0x79f6c6,46,54),(0x8da8d05,49,54),(0x1f847c9b,49,55),(0x6811d09,50,52),(0x6629f513,50,55),(0x42652b4d,50,59),(0x1b9d5b34,51,52),(0x472b89ec,52,53),(0x24052d23,53,53),(0x3d7cf681,53,54),(0x13d06a4d,54,54),(0x4b20c2a5,54,56),(0x8eeadffa,54,59),(0x4e06965,55,56),(0xb3d3ccb,56,58),(0x2c7eff5d,56,59),(0x562234,57,57),(0x8027671c,58,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x66fd8,![10,-3,-40,3,-3,14,-29,-13,7,-27,15,27,26]),(0x247677,![15,-12,-26,2,-21,26,16,22,7,-19,10,-22,-40])]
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
theorem conclusion : AffineWireTree.Solves t391 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N391

namespace W113Vega13.C08.N392
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t392
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t392.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,94478,0x2011011000011,[.raw 2 0x3d75ff5 6 0x13602013902]⟩,⟨2,83680,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13902013a02]⟩,⟨2,0x34463,0x110010000211,[.raw 2 0x35f7ff5 8 0x12d020131020604]⟩,⟨2,37710,0x1002100111100,[.raw 2 0x1fdf55f 6 0x13102013a02]⟩,⟨2,0x1b7db,0x1000210101100,[.raw 2 0x1ff775f 23 0x13b0201290a21201d051c051b051a05140511050d6913]⟩,⟨2,0x2770f,0x1001010110012,[.raw 2 0x1f775f7 23 0x1934012b3222021d021a16190a18021028015013013202]⟩,⟨2,0x2012b,0x111021010011,[.raw 2 0x357ddf5 23 0x323a1937012b01260a200a1d0a1a0a190a0d4b13013b02]⟩,⟨2,9332,0x111201010001,[.raw 2 0x357ddfd 19 0x193819361933012b01281e1d14114b0f013502]⟩,⟨2,11787,0x1101001211001,[.raw 2 0x177dd7d 10 0x12e020b040138020104]⟩,⟨2,0x1a739,0x1010010000112,[.raw 2 0x1df7fd7 31 0x12c02643b323a0533052e022b6423041e2c1d021a0218041214115a033c1b]⟩,⟨2,1969,0x1010010001112,[.raw 2 0x1df7f57 33 0x12c02030401823b463a0538032b0182230a22021e361d021b021904121e115019]⟩,⟨2,33059,0x1101001211011,[.raw 2 0x177dd75 10 0x12e020b020106013802]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t392.length) := [(10089,0,0),(19966,0,1),(19924,0,2),(20294,0,3),(20433,0,4),(20571,0,5),(20067,0,6),(20945,0,7),(20502,0,8),(20764,0,9),(20255,0,10),(19595,0,11),(19397,0,12),(0x127abf,1,1),(21004,1,2),(20293,1,3),(20179,1,4),(19990,1,5),(20524,1,6),(20044,1,7),(19974,1,8),(20451,1,9),(20333,1,10),(20270,1,11),(20993,1,12),(0x12b441,1,14),(0x9b6e9,1,17),(0x1d2fda,1,52),(0x52be2,1,58),(10716,2,2),(20297,2,3),(20199,2,4),(19646,2,5),(20385,2,6),(19561,2,7),(19666,2,8),(20782,2,9),(20160,2,10),(20995,2,11),(21870,2,12),(10152,3,3),(20319,3,4),(20287,3,5),(20283,3,6),(20280,3,7),(20314,3,8),(20280,3,9),(20294,3,10),(20323,3,11),(20271,3,12),(21662,3,43),(0xaa9c1,3,53),(0x172c94,3,59),(10098,4,4),(20413,4,5),(20314,4,6),(20158,4,7),(20394,4,8),(19863,4,9),(20250,4,10),(20396,4,11),(20436,4,12),(10266,5,5),(20202,5,6),(20587,5,7),(20576,5,8),(20108,5,9),(20379,5,10),(20126,5,11),(19437,5,12),(9653,6,6),(20168,6,7),(20197,6,8),(21219,6,9),(19758,6,10),(21122,6,11),(21058,6,12),(0x223bd7,6,44),(0x17fd27,6,55),(9943,7,7),(20587,7,8),(19183,7,9),(20217,7,10),(21066,7,11),(20393,7,12),(0x1ee0e6,7,35),(10314,8,8),(20099,8,9),(20371,8,10),(20121,8,11),(19472,8,12),(9160,9,9),(20521,9,10),(20983,9,11),(21629,9,12),(0xa51da,9,54),(10001,10,10),(20786,10,11),(20663,10,12),(9245,11,11),(19318,11,12),(10387,12,12),(0x4db7c,13,46),(0x62d68,13,51),(0x18ff0,17,44),(0x207e4,17,46),(65239,18,29),(24045,19,46),(0x38aca,23,46),(0x18d22,24,29),(0x44fb6,24,35),(4866,24,46),(0x107b17,24,59),(0x97a0e,25,29),(5896,25,44),(0x8d4aa,25,46),(65667,25,49),(0x639df,25,59),(17796,28,35),(0x522d4,29,29),(0x4bb76,29,32),(5556,29,40),(66310,29,43),(0x224a24,29,55),(0x7499d,29,58),(0x1f8d77,29,59),(34525,30,55),(70453,31,35),(0x1e0ae,32,55),(0x1be9dd,35,39),(14662,35,40),(0x1d876,35,41),(0x2bd75,35,43),(0x34212,35,45),(57328,35,53),(0x2b592b,35,55),(0x7f50f,35,57),(0x733fb1,35,59),(0x21224f,36,46),(0xbc0ea,36,49),(0x64257,36,51),(2098,40,46),(39081,43,44),(17326,43,50),(31342,43,51),(71176,43,52),(3405,43,54),(70577,43,55),(0x2a35e,43,59),(0x6ae7d,44,58),(0x2e4da,45,52),(0x66f23,46,48),(0x827ed,50,52),(0x3c298,50,54),(0x132ddc,50,55),(0x2d7e4,51,54),(0x1399b3,52,53),(0xcf5d8,53,54),(0x1371e0,53,55),(0x10a600,54,55),(0x14896b,54,56),(0x10f87b,54,58),(0x1aa5ad,54,59),(0x70f28e,55,59),(0x8927f,59,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(771,![19,-1,-11,0,-8,4,-6,-25,4,-38,-7,40,29]),(474,![5,-3,11,0,-4,-3,40,-5,-3,-38,18,-25,-7]),(285,![16,-20,-40,0,3,20,-12,14,20,-16,-1,-2,-39]),(3126,![26,31,-27,0,17,-31,28,-21,-31,27,37,40,-38])]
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
theorem conclusion : AffineWireTree.Solves t392 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N392

namespace W113Vega13.C08.N394
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t394
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t394.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x2bfa4,0x1000210101110,[.raw 2 0x1ff7757 21 0x13502193719331932012b01261925281d0a186411]⟩,⟨2,67931,0x2000100111100,[.raw 2 0x3fdf55f 8 0x138020136020b04]⟩,⟨2,0x27a2c,0x1000100121100,[.raw 2 0x1fdf75f 19 0x13802053305300a23041d02190218020d0a0f]⟩,⟨2,39912,0x2011011000011,[.raw 2 0x3d75ff5 8 0x136020138020b04]⟩,⟨2,5389,0x10110201100,[.raw 2 0x3dd7f5f 10 0x12f020137020b020106]⟩,⟨2,52550,0x1001010110012,[.raw 2 0x1f775f7 23 0x1934012b3222021d021a16190a18021028015013013202]⟩,⟨2,80773,0x111201010001,[.raw 2 0x357ddfd 21 0x193719331932012b01261925281d0a186411013502]⟩,⟨2,0x368d8,0x110010000211,[.raw 2 0x35f7ff5 10 0x12d0201370131013006]⟩,⟨2,66504,0x1101001210001,[.raw 2 0x177ddfd 8 0x137020b04012702]⟩,⟨2,38504,0x1101001210011,[.raw 2 0x177ddf5 10 0x137020b020106012f02]⟩,⟨2,55550,0x110010000112,[.raw 2 0x35f7fd7 19 0x12d02053805320a2e021d041702140213140f]⟩,⟨2,26958,0x1001001210001,[.raw 2 0x1f7ddfd 19 0x1370205330a22041e021d021802100a010f0f]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t394.length) := [(2335,0,0),(3922,0,1),(3848,0,2),(4106,0,3),(4404,0,4),(3925,0,5),(4446,0,6),(3456,0,7),(3992,0,8),(4236,0,9),(3921,0,10),(4832,0,11),(3735,0,12),(1683,1,1),(3860,1,2),(3936,1,3),(4474,1,4),(4097,1,5),(4552,1,6),(3218,1,7),(4714,1,8),(4810,1,9),(4477,1,10),(4388,1,11),(3321,1,12),(0x967dd,1,48),(0x10649d,1,52),(0x64beb,1,53),(2213,2,2),(4033,2,3),(4067,2,4),(4281,2,5),(3859,2,6),(4003,2,7),(4497,2,8),(3924,2,9),(3778,2,10),(4106,2,11),(4328,2,12),(2067,3,3),(4166,3,4),(4147,3,5),(4113,3,6),(4080,3,7),(4157,3,8),(4150,3,9),(4103,3,10),(0xd9ce5,3,11),(4076,3,12),(0x21c95,3,16),(0x38322,3,17),(3215,3,23),(31268,3,24),(0xa8d87,3,25),(94987,3,27),(0x99675,3,37),(57659,3,38),(2091,4,4),(4010,4,5),(3942,4,6),(4545,4,7),(3708,4,8),(3744,4,9),(3843,4,10),(3960,4,11),(4186,4,12),(2122,5,5),(3867,5,6),(4389,5,7),(4169,5,8),(3888,5,9),(3917,5,10),(3864,5,11),(4367,5,12),(2138,6,6),(4193,6,7),(3637,6,8),(4156,6,9),(4399,6,10),(4266,6,11),(4118,6,12),(1990,7,7),(4812,7,8),(4616,7,9),(4348,7,10),(3564,7,11),(3485,7,12),(1886,8,8),(3527,8,9),(3795,8,10),(3707,8,11),(4818,8,12),(2042,9,9),(4591,9,10),(3886,9,11),(4305,9,12),(2511,10,10),(3789,10,11),(3971,10,12),(2532,11,11),(4313,11,12),(0x15873b,11,29),(0xbd91e,11,46),(0x11662c,11,56),(1991,12,12),(0x353e24,12,35),(0x87666,13,46),(0x9a85c,13,53),(79152,16,51),(0x5b3cb,17,35),(1665,17,51),(6574,18,43),(58891,18,51),(0x22429,24,35),(0x1dcb9,24,46),(0x46c18,24,47),(15274,24,50),(0x52790,24,53),(0x38fb2,24,54),(67780,24,56),(0x1bade,25,29),(0x4788a,25,35),(65386,25,46),(20645,25,47),(0x3facb,25,54),(14429,29,32),(0xcbfb8,29,36),(1406,29,40),(0x6029d,29,51),(0x81434,29,55),(86897,30,51),(71167,32,51),(0x46d8bb,35,36),(0x542ed,35,37),(99577,35,38),(0x157540,35,45),(0x179620,35,51),(0x1606b8,35,52),(0x28710c,35,53),(0x2afe40,35,55),(0x22f56,35,56),(0x14084c,36,51),(2855,39,54),(26497,43,47),(20897,43,51),(28230,43,52),(18772,43,55),(0xab317,44,48),(0xcadbd,44,52),(0x772d5,45,52),(0xee35d,46,51),(0x22cc6,46,52),(0x5112a,47,47),(0x6ec45,47,54),(0x69b25,48,53),(0x503af,48,54),(0xa9072,48,56),(0x854c9,50,51),(87288,50,52),(0xa786d,51,52),(77625,51,55),(0x97f82,52,56),(0xa8ab4,53,56),(0xb51d2,56,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(155,![15,8,14,0,-18,-4,1,-26,-4,-11,-14,40,23]),(1196,![31,9,-40,0,5,-22,35,-20,-22,32,40,27,-31]),(75871,![1,0,-4,0,1,1,-2,3,1,-1,1,-3,-2]),(641,![31,-6,-4,1,23,-1,-3,-10,-6,-18,-40,22,-8]),(1727,![11,40,9,3,-20,-5,-15,32,-29,-27,-10,-6,34])]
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
theorem conclusion : AffineWireTree.Solves t394 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N394

namespace W113Vega13.C08.N397
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t397
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t397.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x54d31,0x1101021010011,[.raw 2 0x177ddf5 8 0x13a020b04012f02]⟩,⟨2,40867,0x1001021010011,[.raw 2 0x1f7ddf5 8 0x13a02012f020b04]⟩,⟨2,69776,0x112011000011,[.raw 2 0x35f5ff5 6 0x13802013102]⟩,⟨2,45784,0x110011000211,[.raw 2 0x35f5ff5 8 0x12d020604013102]⟩,⟨2,14819,0x1101001210001,[.raw 2 0x177ddfd 8 0x137020b04012702]⟩,⟨2,83173,0x1002100111100,[.raw 2 0x1fdf55f 6 0x13102013802]⟩,⟨2,3095,0x1000120111100,[.raw 2 0x1fdf55f 11 0x1935012b01261907013802]⟩,⟨2,7663,0x10110201110,[.raw 2 0x3dd7f57 8 0x127020137020b04]⟩,⟨2,44449,0x111021010001,[.raw 2 0x357ddfd 11 0x1938012b01261907013502]⟩,⟨2,30780,0x111201010001,[.raw 2 0x357ddfd 21 0x193719331932012b01261925281d0a186411013502]⟩,⟨2,91529,0x1001010110012,[.raw 2 0x1f775f7 23 0x1934012b3222021d021a16190a18021028015013013202]⟩,⟨2,4711,0x1101001012011,[.raw 2 0x177ddf5 6 0x13902012f02]⟩,⟨2,0x34b68,0x110010000211,[.raw 2 0x35f7ff5 8 0x12d020131020604]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t397.length) := [(20237,0,0),(40600,0,1),(40824,0,2),(40497,0,3),(40606,0,4),(40405,0,5),(40684,0,6),(40700,0,7),(40424,0,8),(40685,0,9),(40284,0,10),(40232,0,11),(40292,0,12),(20219,1,1),(40145,1,2),(40568,1,3),(40410,1,4),(40682,1,5),(40218,1,6),(40329,1,7),(40614,1,8),(40313,1,9),(40736,1,10),(40762,1,11),(40811,1,12),(0x4c0d8,1,17),(0xa7aed,1,50),(12440,1,52),(0x33f420,1,55),(0x276f56,1,56),(19564,2,2),(40642,2,3),(40226,2,4),(41115,2,5),(39389,2,6),(39804,2,7),(40838,2,8),(39746,2,9),(41380,2,10),(41372,2,11),(41569,2,12),(20233,3,3),(40535,3,4),(40413,3,5),(40686,3,6),(40588,3,7),(40457,3,8),(40645,3,9),(40435,3,10),(40435,3,11),(40353,3,12),(0x398d5b,3,53),(77021,3,55),(20229,4,4),(40635,4,5),(40202,4,6),(40402,4,7),(40546,4,8),(40339,4,9),(40724,4,10),(40618,4,11),(40754,4,12),(20111,5,5),(41066,5,6),(40791,5,7),(40342,5,8),(40846,5,9),(40123,5,10),(40189,5,11),(40010,5,12),(19774,6,6),(39957,6,7),(40840,6,8),(39835,6,9),(41244,6,10),(41228,6,11),(41407,6,12),(20076,7,7),(40682,7,8),(40140,7,9),(40928,7,10),(40946,7,11),(41025,7,12),(20211,8,8),(40722,8,9),(40338,8,10),(40360,8,11),(40254,8,12),(20016,9,9),(40997,9,10),(40983,9,11),(41130,9,12),(0x8fef1,9,54),(19997,10,10),(40018,10,11),(39844,10,12),(20024,11,11),(39874,11,12),(0x5a0436,11,57),(19848,12,12),(0xec940,13,55),(13426,13,57),(0x425cd,14,57),(94040,15,29),(34615,17,43),(46610,17,57),(5190,18,29),(0x33118,18,44),(62869,19,29),(0x81ecb,20,53),(4333,21,29),(1625,24,43),(0x6613b,24,44),(0x325b7,24,47),(90054,24,53),(0xa3d56,24,55),(60677,29,30),(0x2efb3,29,31),(0x5e577,29,37),(0x58211,29,44),(0x4d175,29,46),(0x5c4e0,29,50),(83102,29,53),(98500,29,57),(0xac390,29,58),(21955,31,57),(0x8aff6,32,45),(0x4024f,32,51),(0x1e411,32,52),(0x76991,32,55),(0xa8419,32,57),(60702,33,57),(0xe8e83,35,36),(0x963df,35,45),(0x274844,35,50),(0x221c13,35,52),(0x2058ea,35,55),(93521,35,56),(0x7fbb4,35,58),(0x2156c,36,43),(0x2bbfe1,36,45),(0x9c6da,36,57),(0x380c3,39,50),(0x134d58,39,52),(0x1796d4,39,55),(4111,43,49),(96993,43,51),(97614,43,52),(35846,43,55),(0x994eb,44,51),(0x129769,44,52),(0x24a2d7,44,53),(0x190189,44,56),(55979,45,45),(0x45460,45,55),(0xf8fb8,45,56),(0x4bc36,45,57),(0x906da,47,49),(0x9c2d3,47,53),(0xabf31,47,54),(0x4a4f0,49,54),(0x517c5,51,53),(0x19f1d7,51,54),(0x2fe7b,54,54),(0x197472,55,58),(0x1c74b5,57,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(547,![9,-11,-40,5,-9,18,-34,-20,10,-23,25,24,31]),(93844,![1,-1,-2,4,0,-2,-2,2,1,4,2,-4,-1]),(83884,![2,1,-4,0,-3,4,1,3,-1,0,-2,2,-4])]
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
theorem conclusion : AffineWireTree.Solves t397 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N397

namespace W113Vega13.C08.N398
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t398
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t398.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0x24070b7e37dcbd29a104a,0x112011000011,[.raw 2 0x35f5ff5 6 0x13802013102]⟩,⟨2,0xf869d18f7d9e5170d34d6,0x1021011000011,[.raw 2 0x1f75ff5 29 0x13602143a05390f34052d012b0a231220041d0a180214041014013219]⟩,⟨2,0x564d3d6132cd1a9d02b12,0x110112001110,[.raw 2 0x35d7f57 6 0x13002013702]⟩,⟨2,0x1451cdccc4319bd7617704,0x110011000211,[.raw 2 0x35f5ff5 8 0x12d020604013102]⟩,⟨2,0xb6da2194db6c1824cab2c,0x110211000011,[.raw 2 0x35f5ff5 8 0x138022404013102]⟩,⟨2,0x15021a7ddbb1a011ecf872,0x1002100111100,[.raw 2 0x1fdf55f 6 0x13102013802]⟩,⟨2,0x7287dc43ae1171d60bab4,0x1101001210001,[.raw 2 0x177ddfd 8 0x137020b04012702]⟩,⟨2,0x71358302ddc1fa2f8ab2e,0x1001011210011,[.raw 2 0x1f75df5 23 0x1290521051e0a1a2019051705150511050d6913013a02]⟩,⟨2,0x271ad7a28d5cfb787f949a,0x1001010210011,[.raw 2 0x1f77df5 25 0x1934012b3222021d021a16190a18021028015013013a020604]⟩,⟨2,0x10a523f95b44720c7c106e,0x111201010001,[.raw 2 0x357ddfd 21 0x193719331932012b01261925281d0a186411013502]⟩,⟨2,0x4d2a52d7603709e55dde,0x1000210101110,[.raw 2 0x1ff7757 21 0x13502193719331932012b01261925281d0a186411]⟩,⟨2,0x1491ce6155c14e44568f72,0x1000120101110,[.raw 2 0x1fdf757 11 0x135021938012b01261907]⟩,⟨2,0xef0b866d18acbd60ae5c,0x111001210001,[.raw 2 0x357ddfd 31 0x2933a029338029337152b052a15260a942301d21d641c320e089a15013502]⟩,⟨2,0xc14ac16b4bb3c9f719894,0x10110201110,[.raw 2 0x3dd7f57 8 0x127020137020b04]⟩,⟨2,0x1f4ea3c10aee07198aafd4,0x120100111100,[.raw 2 0x37df55f 29 0x143a05390f34052d012b0a231220041d0a180214041014013219013602]⟩,⟨2,0x7269934957584cdfc49fc,0x110101001102,[.raw 2 0x35ddf5f 23 0x132021934012b3222021d021a16190a18021028015013]⟩,⟨2,0x7a33670d9e94a694cc638,0x110010000211,[.raw 2 0x35f7ff5 8 0x12d020131020604]⟩,⟨2,0x1319064441fa5b22d48926,0x110010000112,[.raw 2 0x35f7fd7 27 0x12d020a370535053205310f2e0a240221041d0617041404122817]⟩,⟨2,0x3ad131f617b9d2f6aeaaa,0x1000010101112,[.raw 2 0x1ff7757 25 0x135012e012d06193719331932012b01261925281d0a186411]⟩,⟨2,0x6eb7b3cdb0c9fcdfedea,0x1001000111102,[.raw 2 0x1f7f55f 12 0x131012e012d060138022404]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t398.length) := [(0xdeca493ad02966b61031c,3,40),(0xf2e0abe231a7296f00464,11,43),(0x72f61f0d9e0f89377d128,13,44),(0xf4e4df6b2b29b3e4e0a62,13,46),(0x677fb560a08c51bc5791c,13,54),(0x23d9a0de0ae90882fa008c,13,57),(0x176a52f6b988b3705dc72c,14,44),(0x569eff76e89bae1066fb08,14,57),(0x279d7af2128fef46116e26,15,53),(0x17f264d46eb0730c02e3ba,15,57),(0x44a891011214e36381f64,16,43),(0x2494f12e5f06f6867caba8,16,44),(0x7b960ecede310eaec97aa,16,57),(0x170154a0fd4eb5271822bc,17,17),(0x26c542ee164133f30e498,17,29),(0xe751d58061aba5b81cfa2,17,58),(0x830053541fbb599b66d00,18,29),(0x184b5c149bc40e80f4eda,18,43),(0x1a98fa1a6b2d1afad3d860,18,57),(0x30e389dc20c0cadefd161e,19,58),(0x18317c37025b8d0657f8e4,20,24),(0x14950fc9fd8f0ee015f8c,20,51),(0x2c3fe33deab0552ee472a2,20,53),(0x223023582a2c4c80132a9a,21,51),(0x2eb7f0cf738921aef85d68,21,56),(0x1483463562e6d35791bcd4,22,36),(0xaf1896d3c920291c9d312,22,44),(0xb8c6064127c4cc31b04f4,22,48),(0xfadc84794b5d83ab224a4,22,51),(0x2491bf63d0c818608f6b92,22,52),(0x2a03c26d1a5280c54b384e,22,53),(0x123fa2c8d09c041c19e20,22,54),(0x1183015bae0fac4182a68,23,24),(0x8a327cf9ee7a1ca79eba0,23,29),(0x1c25860c7e115b1ca2c6c0,23,47),(0x11f6935a46cab760b236c,24,24),(0xfd908076d9408e9352c8,24,25),(0x24ef7b18385d1d860881e,24,43),(0x12efe757568ca102d11f9c,24,55),(0xd85b4e2963d13954df5c,25,40),(0x4590dc490f78eaaeee8280,25,55),(0x36a0af1d1735ca7bd38ac,27,29),(0x3d75afa8d6359370d6381c,27,54),(0x37227149a09c962233eb4,28,43),(0x9af9b5ead77a86b90e7a,29,42),(0x11cf7bf5ebb903526d946,30,43),(0x4a9ff3af7cf0753ffb6a4e,30,58),(0xdae01a38fc4757c063d16,31,44),(0x78afb27262e8e87be338a,31,54),(0xd382f2dfba937e540eb9c,31,58),(0x2f1617164e563818880830,32,36),(0x3ca4f26256e5fa073ec1e,33,51),(0x578f06ca664e5d478d408,33,57),(0x13c00847cc3e4668c678ac,33,58),(0x6f250f031a6b1ba97789e,34,43),(0x7837ed7dd9f4203fdf6e9,38,46),(0x373f2cadcb1e2dd67a989,38,47),(0x82e84c2df7068d922e10,38,53),(0x38ede8cbd93ced1d4818d,38,54),(0x248f6cfb0a6bee82c2134f,38,58),(0x24d835a9e7fd0233670f,40,43),(0x501772b55d24d13423638,40,54),(0x26fa29cdb3a8899c8e32e,40,57),(0x2a9c8964e02c238021204,41,55),(0x4aa97ca27d9eaabbfa948,42,45),(0xdade1e2501942616404b,42,57),(0x4edf1a0121f502f528a1,43,43),(0x4101992040aedc6f9533f,43,51),(0x3468f6c9e456fc8480632,43,56),(0x3069e13b79caacc400e53,43,57),(0x702ebb5c1e7fb2374fe69,43,58),(0x4ccf17950a6f265f6827e4,54,56)]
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
theorem conclusion : AffineWireTree.Solves t398 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N398

namespace W113Vega13.C08.N400
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t400
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t400.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,78742,0x112011000011,[.raw 2 0x35f5ff5 6 0x13802013102]⟩,⟨2,0x2237e,0x1001010101102,[.raw 2 0x1f7775f 16 0x13801370135013301310a013a022404]⟩,⟨2,0x22858,0x1121001010011,[.raw 2 0x177ddf5 8 0x13a020c04012f02]⟩,⟨2,0x22139,0x1020110101100,[.raw 2 0x1fd775f 8 0x12f020c04013a02]⟩,⟨2,45116,0x10110201110,[.raw 2 0x3dd7f57 8 0x127020137020b04]⟩,⟨2,0x33e09,0x110010000211,[.raw 2 0x35f7ff5 8 0x12d020131020604]⟩,⟨2,16560,0x1000120111100,[.raw 2 0x1fdf55f 11 0x1935012b01261907013802]⟩,⟨2,91754,0x1002100111100,[.raw 2 0x1fdf55f 6 0x13102013802]⟩,⟨2,4582,0x110010000112,[.raw 2 0x35f7fd7 27 0x12d020a370535053205310f2e0a240221041d0617041404122817]⟩,⟨2,28186,0x111001020011,[.raw 2 0x357dff5 11 0x13a021935012b01261907]⟩,⟨2,29917,0x121001010011,[.raw 2 0x377ddf5 8 0x13a02012f020c04]⟩,⟨2,57761,0x1001010110012,[.raw 2 0x1f775f7 23 0x1934012b3222021d021a16190a18021028015013013202]⟩,⟨2,13759,0x121001011011,[.raw 2 0x377dd75 10 0x13a0203040139020c04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t400.length) := [(12810,0,0),(28033,0,1),(26788,0,2),(26851,0,3),(27976,0,4),(27255,0,5),(27964,0,6),(25892,0,7),(27104,0,8),(28168,0,9),(25982,0,10),(27211,0,11),(28013,0,12),(13678,1,1),(26827,1,2),(26884,1,3),(26297,1,4),(25727,1,5),(26221,1,6),(27827,1,7),(26270,1,8),(26159,1,9),(27723,1,10),(26498,1,11),(26952,1,12),(0x11bf29,1,51),(0x32a9b0,1,55),(12588,2,2),(26890,2,3),(26450,2,4),(28660,2,5),(27464,2,6),(26674,2,7),(28221,2,8),(27604,2,9),(26118,2,10),(26631,2,11),(25519,2,12),(13432,3,3),(26901,3,4),(26924,3,5),(96381,3,6),(26881,3,7),(26886,3,8),(26879,3,9),(26872,3,10),(26873,3,11),(26914,3,12),(0x28ffa,3,14),(11470,3,17),(2475,3,25),(0x186e7,3,37),(98661,3,38),(13005,4,4),(26787,4,5),(26244,4,6),(27696,4,7),(26926,4,8),(26114,4,9),(27424,4,10),(26443,4,11),(25821,4,12),(12831,5,5),(25881,5,6),(27282,5,7),(25853,5,8),(25607,5,9),(27774,5,10),(27114,5,11),(27286,5,12),(12935,6,6),(27780,6,7),(26210,6,8),(25690,6,9),(27876,6,10),(26659,6,11),(26583,6,12),(13047,7,7),(27101,7,8),(27970,7,9),(26138,7,10),(27171,7,11),(27689,7,12),(13008,8,8),(26034,8,9),(27523,8,10),(27077,8,11),(27379,8,12),(12732,9,9),(28076,9,10),(26597,9,11),(26581,9,12),(13010,10,10),(27063,10,11),(27123,10,12),(13382,11,11),(26280,11,12),(0x13a906,11,44),(12813,12,12),(0x78ac7,13,46),(47885,16,51),(0x45c98,16,53),(20528,17,35),(0x2c0a3,17,46),(0x79452,17,53),(0x995dd,18,35),(4569,18,43),(2821,20,51),(0x1f680,22,51),(0xc334e,22,53),(0x42b58,24,46),(6870,24,53),(0x9adf9,24,55),(0x1be7f,25,47),(0x2b4f8,25,49),(19136,25,54),(19218,25,56),(98442,29,36),(0x3a589,29,48),(44443,32,50),(12932,32,53),(0x2a736,33,51),(0x19535,34,51),(84080,35,38),(0x14f4a2,35,48),(57346,35,50),(0x285c86,35,51),(0x2ab64b,35,53),(0x4ad9a,35,54),(0x2efde4,35,55),(0x177122,35,56),(0xb8a89,35,57),(36386,36,43),(0xd2258,36,51),(28015,38,44),(3580,38,53),(0x25b38,39,51),(0x589fb,39,56),(4056,40,44),(7376,41,51),(2780,43,46),(13065,43,51),(30309,43,52),(0x5ed62,44,46),(0x1aa9e,44,52),(0xf317d,44,53),(0x47428,44,55),(0x119457,44,56),(44297,45,46),(0x6d8b8,45,52),(0xa366a,46,51),(0x3375b,47,48),(0x4becc,47,53),(0x2a320,48,49),(0x6201a,51,53),(0x835a3,52,55),(0x12ab8e,52,58),(78578,53,53),(4654,53,57),(0x32019,54,56),(0x6e3a8,54,57),(0xac050,55,58),(0xb6413,56,58),(78918,57,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(44620,![2,0,-2,0,-1,1,-1,-3,1,-3,0,4,3]),(955,![21,-3,-40,0,-25,24,-2,14,22,-1,-1,-14,-39]),(2201,![14,40,-18,0,-1,-20,4,11,-8,7,5,-9,15]),(973,![33,-24,22,0,-21,-32,-33,28,-22,-40,32,-6,-8])]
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
theorem conclusion : AffineWireTree.Solves t400 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N400

namespace W113Vega13.C08.N402
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t402
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t402.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0xb6cb949206786,0x112011000011,[.raw 2 0x35f5ff5 6 0x13802013102]⟩,⟨2,0xe8f0bca125c00,0x1001010110012,[.raw 2 0x1f775f7 23 0x1934012b3222021d021a16190a18021028015013013202]⟩,⟨2,0x166765106e7a38,0x1002100111100,[.raw 2 0x1fdf55f 6 0x13102013802]⟩,⟨2,0x7731bcd2b85ca,0x1000120111100,[.raw 2 0x1fdf55f 11 0x1935012b01261907013802]⟩,⟨2,0x83ca8c1b172c2,0x110011000211,[.raw 2 0x35f5ff5 8 0x12d020604013102]⟩,⟨2,0x1478b831dc2830,0x1001010100112,[.raw 2 0x1f777d7 16 0x138013701350131012d0a013b022404]⟩,⟨2,0x613f792052d9a,0x10110201110,[.raw 2 0x3dd7f57 8 0x127020137020b04]⟩,⟨2,0x1dd0db43787a78,0x1000210101100,[.raw 2 0x1ff775f 23 0x13a0201290a21201d051c051b051a05140511050d6913]⟩,⟨2,0x5067f4d45ba84,0x1000120101100,[.raw 2 0x1fdf75f 19 0x13a02053b052d021e021d02190218020d0a0f]⟩,⟨2,0xd55481f2639d4,0x1000120101110,[.raw 2 0x1fdf757 11 0x135021938012b01261907]⟩,⟨2,0x115ea4a3f8b0f2,0x1001010100102,[.raw 2 0x1f777df 18 0x13a013801370131012d0a013b0224020106]⟩,⟨2,0x1bda1c8f034ce,0x10110200110,[.raw 2 0x3dd7fd7 10 0x139020104012e020b04]⟩,⟨2,0x16ec530076cb60,0x110010000211,[.raw 2 0x35f7ff5 8 0x12d020131020604]⟩,⟨2,0xbf6b3b41696da,0x1010010000112,[.raw 2 0x1df7fd7 31 0x12c022d3a193805350533052e012b3223021e161d021802120a1128031e1b]⟩,⟨2,0xdfd919695348,0x1010010001102,[.raw 2 0x1df7f5f 29 0x13b013a012c061e3a19381435012b3223021e161d021a02130a111e15]⟩,⟨2,0x465d99febf12a,0x111001210011,[.raw 2 0x357ddf5 25 0x3238012902842328203e1d141a141614130a0d01cd13013a02]⟩,⟨2,0x3feddb3956986,0x1121001011001,[.raw 2 0x177dd7d 10 0x13b020c040139020104]⟩,⟨2,0xecf2686b7ff42,0x111201010001,[.raw 2 0x357ddfd 29 0x4b3a01af3701af336432042b042a04280b2602a21d2818058a15013502]⟩,⟨2,0xee10b8359688,0x1011011000012,[.raw 2 0x1d75ff7 30 0x13602413a553550330532042b018c231e22041e3a1d021b021224115f19]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t402.length) := [(0x20cfabb6e50ff4,1,26),(0x1a889fae6b4e24e,9,57),(0x3a09f2bd630ac6,13,46),(0x1d49e272e42738,13,53),(0x6cdcc4fc2859d2,13,59),(0x777f84f0ee5540,14,35),(0x4f079e3b25668,15,53),(0xd7d1f26829ca2,16,45),(0x3032e6c2877f10,16,51),(0x1b7d7484bf48c,16,53),(0x1de6e91ce43a68,17,17),(0x2e623c0e6f540,17,32),(0x7ce3657034cda4,17,44),(0x6868fd8a3b80e,19,45),(0x22e87566c4255c,20,53),(0x34190ac483ea02,20,58),(0x1f93df28e78bf4,21,58),(0x1fa833f70fa65c,24,35),(0x387b8701f4e3e,24,46),(0x27658474928b70,24,49),(0xddf6918aba16c,24,53),(0x18dbaeba9b193e,24,54),(0x3a6220ab113114,24,55),(0x6c2c326d5f7bb0,25,35),(0x3291304656a772,25,44),(0x25c708bcc86958,25,49),(0x15b20267f8b764,25,52),(0xde5cddc98907a,25,54),(0x34c15562261f44,26,35),(0x1a42d62b399ca8,26,53),(0x286dce1fff5f7c,29,29),(0x2089c4897512e,29,43),(0x1e0630a623f1a4,29,51),(0xd0cecf1689aa0,29,56),(0x9d5a0f8cae374,30,58),(0x54d4a5f100d32,31,58),(0x31f0b28b279b4,32,32),(0xe3c6d08733ace,32,44),(0x13e9b5785f7366,33,58),(0x19bb725138bef6,35,38),(0x660534ec4d72a,35,41),(0x17c55581198004,35,42),(0x13050da32236e4,35,43),(0xf560a98656e56,35,52),(0xc240b5936a8a,38,44),(0xf10e32a349dd8,38,53),(0x6b6f91a882d1d,38,58),(0x43b81340c37063,39,59),(0x264a5e2ec8cf4,40,58),(0x59c728729c461,40,59),(0x3eb4e671dc5cf,41,58),(0x2871b597c29b,43,43),(0x351b3ddb34445,43,47),(0x371e8320632c9,43,52),(0x183c4281133e35,43,58),(0x39a5665e9f741,43,59),(0x96ee84369f6592,44,44),(0xb9a3fda8be269e,44,45),(0x10c915224ff73b3,44,48),(0xbef971be699883,45,52),(0xb97e6a84709613,45,55),(0x181bf28df4b24,45,57),(0x8c3492a421e664,46,52),(0x20dc9574e0c3db,47,47),(0xf09936c9fbac4,48,52),(0x3685771f4b7673,51,53),(0x55bf92b330fba,52,53),(0x3cfee6515d68ee,54,56),(0x68b31862b10436,55,56),(0x9abd9dcae19d1,55,57),(0x6997e22a757188,56,57),(0x27462fe96cb9b7,57,57),(0x68ee2e9741394a,59,59)]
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
theorem conclusion : AffineWireTree.Solves t402 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N402

namespace W113Vega13.C08.N405
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t405
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t405.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,37333,0x112011000011,[.raw 2 0x35f5ff5 6 0x13802013102]⟩,⟨2,84404,0x1001021010011,[.raw 2 0x1f7ddf5 21 0x13d020a3a0a3805330a220420021d021802100f11]⟩,⟨2,47804,0x1001021011011,[.raw 2 0x1f7dd75 10 0x13d0203040139020b04]⟩,⟨2,25666,0x1000210101110,[.raw 2 0x1ff7757 35 0x1350202c53c01c83902c5337d32172b0a2a1c26059e1d321c321801821250110e8819]⟩,⟨2,62376,0x1000210101100,[.raw 2 0x1ff775f 23 0x13a0201290a21201d051c051b051a05140511050d6913]⟩,⟨2,34087,0x1000120111100,[.raw 2 0x1fdf55f 11 0x1935012b01261907013802]⟩,⟨2,62482,0x1002100111100,[.raw 2 0x1fdf55f 6 0x13102013802]⟩,⟨2,93660,0x1001010110012,[.raw 2 0x1f775f7 23 0x1934012b3222021d021a16190a18021028015013013202]⟩,⟨2,7153,0x1000210100110,[.raw 2 0x1ff77d7 35 0x13b0202de3301c83202de2e0b280e261e211e1f03d61d6e181e141e1207b603099719]⟩,⟨2,29985,0x1101001210011,[.raw 2 0x177ddf5 10 0x137020b020106012f02]⟩,⟨2,4764,0x1001001210011,[.raw 2 0x1f7ddf5 23 0x1370201040a3a0a3805330a220420021d021802100f11]⟩,⟨2,64803,0x111021010001,[.raw 2 0x357ddfd 11 0x1938012b01261907013502]⟩,⟨2,68991,0x111021010011,[.raw 2 0x357ddf5 23 0x3238012b0a20021e021d021a0a180c0d28013713013a02]⟩,⟨2,0x2db6d,0x110010000211,[.raw 2 0x35f7ff5 10 0x12d0201370131013006]⟩,⟨2,57944,0x111201010001,[.raw 2 0x357ddfd 35 0x2c53c01c83902c5337d32172b0a2a1c26059e1d321c321801821250110e8819013502]⟩,⟨2,62172,0x1010010000112,[.raw 2 0x1df7fd7 31 0x12c02643a32380533052e022b6423041e2c1d021a0218041214115a033c1b]⟩,⟨2,69130,0x1010010001112,[.raw 2 0x1df7f57 30 0x12c020304053b7d3a0a394b38032b018223021e361d021a06121e115017]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t405.length) := [(1438,0,0),(2876,0,1),(3181,0,2),(3108,0,3),(2843,0,4),(2705,0,5),(2914,0,6),(3347,0,7),(2687,0,8),(3247,0,9),(2714,0,10),(2815,0,11),(3222,0,12),(1494,1,1),(3010,1,2),(2996,1,3),(2898,1,4),(2975,1,5),(2921,1,6),(2987,1,7),(3003,1,8),(2968,1,9),(3000,1,10),(2968,1,11),(2949,1,12),(0x17c772,1,14),(92905,1,17),(0x342c2,1,26),(1331,2,2),(2834,2,3),(3012,2,4),(2971,2,5),(2896,2,6),(2904,2,7),(3010,2,8),(2832,2,9),(2931,2,10),(3158,2,11),(3037,2,12),(1420,3,3),(3051,3,4),(2930,3,5),(2983,3,6),(2924,3,7),(2943,3,8),(2965,3,9),(2963,3,10),(2966,3,11),(2905,3,12),(0x49e67,3,16),(41512,3,40),(1477,4,4),(3038,4,5),(2937,4,6),(2914,4,7),(2994,4,8),(2924,4,9),(3029,4,10),(2882,4,11),(2821,4,12),(1703,5,5),(3134,5,6),(2439,5,7),(3382,5,8),(2679,5,9),(3468,5,10),(2856,5,11),(2347,5,12),(1447,6,6),(2762,6,7),(3123,6,8),(2727,6,9),(3098,6,10),(3099,6,11),(2889,6,12),(1733,7,7),(2450,7,8),(3088,7,9),(2269,7,10),(3410,7,11),(3947,7,12),(1669,8,8),(2703,8,9),(3464,8,10),(2848,8,11),(2348,8,12),(1384,9,9),(2453,9,10),(3534,9,11),(3703,9,12),(0x66af8,9,44),(0xc1759,9,54),(1736,10,10),(3147,10,11),(2410,10,12),(1028,11,11),(2433,11,12),(1689,12,12),(51427,13,45),(0xd51c2,13,46),(0x1d563,13,51),(0x6a496,13,55),(254,17,43),(0x39f7e,17,44),(23406,18,29),(7495,18,35),(1183,19,43),(1194,20,53),(13219,20,58),(0x777f5,24,55),(25099,29,29),(27146,29,32),(0x6967d,29,34),(0x1d9a37,29,35),(0x18d358,29,36),(3387,29,40),(6970,29,41),(18279,29,43),(0x9d6a0,29,52),(0xc70bf,29,56),(0xb2a4e,32,45),(0x4fbaf,32,46),(0x5535c,32,51),(0x57f92e,35,35),(0x39c819,35,36),(59973,35,46),(0x87175,35,50),(0x3682ad,35,52),(0xa67d8,35,53),(0x12612a,35,55),(0x209bbc,35,56),(0x451984,35,58),(0x591c5,39,46),(0x26ebf2,39,58),(86508,43,45),(61608,43,46),(5429,43,50),(7993,43,51),(33900,43,52),(0x18fcd,43,58),(0x97e4d,44,48),(0x52467,44,51),(0xba6e2,44,53),(0x735f6,44,56),(0x1d1a9f,45,52),(0x191b43,45,54),(0x34128,46,48),(0x1c8f5,46,56),(0x30fac,50,52),(32561,50,61),(0xa6a77,51,52),(0x2a631,51,54),(0xb5c67,52,53),(0x339c5e,52,58),(0x325bd,53,60),(0x44c25,54,56),(0x1fa4b,55,57),(0x3133e,55,61),(0x3e908,56,60),(0x1adfc,57,59),(0xb1d3d,58,58),(0x514e5,58,60)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(847,![11,0,-17,0,-1,5,-10,-14,5,-26,-10,40,26]),(719,![7,0,-22,0,-12,6,-6,28,6,21,8,-40,-24]),(73,![18,0,0,0,-5,-30,-9,37,-30,20,-34,3,40])]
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
theorem conclusion : AffineWireTree.Solves t405 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N405

namespace W113Vega13.C08.N406
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t406
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t406.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 22 → CachedRows.Data := ![⟨2,0x11d70453194ffd144ac76,0x1021011000001,[.raw 2 0x1f75ffd 24 0x13c02193d1934012b1620021d021a0a1802100196013713]⟩,⟨2,0x2c50fed416cee8eafa088,0x1001010210011,[.raw 2 0x1f77df5 27 0x1934012b3222021d021a16190a18021028015013013d0137013006]⟩,⟨2,0x205a96df1bc3248f6d73a,0x120100111100,[.raw 2 0x37df55f 23 0x193d1934012b1620021d021a0a18021028013713013602]⟩,⟨2,0x1eca397788f8b21998da,0x1021011010001,[.raw 2 0x1f75dfd 13 0x1936012b01261907013d020104]⟩,⟨2,0x20b432dd1db711a0986a,0x1001011210011,[.raw 2 0x1f75df5 23 0x1290521051e0a1a2019051705150511050d6913013d02]⟩,⟨2,0x19262387e017c4a02a048,0x1002100111100,[.raw 2 0x1fdf55f 6 0x13102013802]⟩,⟨2,0x1387a0af19eb914415534,0x110011000211,[.raw 2 0x35f5ff5 10 0x1370130012d06013102]⟩,⟨2,0x5707702f0427d5ee63cc,0x110211000011,[.raw 2 0x35f5ff5 8 0x138022404013102]⟩,⟨2,0x119f9a103424887defd8,0x10110200100,[.raw 2 0x3dd7fdf 10 0x13902012e020b020106]⟩,⟨2,0xdb98712beb1c5b5256c4,0x10110200110,[.raw 2 0x3dd7fd7 10 0x139020104012e020b04]⟩,⟨2,0x9f5402a8f2460c2435f4,0x1000210100110,[.raw 2 0x1ff77d7 35 0x13b0202de3301c83202de2e0b280e261e211e1f03d61d6e181e141e1207b603099719]⟩,⟨2,0x59260da549be6117f822,0x1000210101100,[.raw 2 0x1ff775f 23 0x13a0201290a21201d051c051b051a05140511050d6913]⟩,⟨2,0xe3bed0eb5ac23db82e82,0x1000120100110,[.raw 2 0x1fdf7d7 13 0x13b021938012b012632031909]⟩,⟨2,0x362e5e3e7f3feacc9e8a,0x1000120101110,[.raw 2 0x1fdf757 11 0x135021938012b01261907]⟩,⟨2,0xeb5deb645e1a96763b64,0x110101001102,[.raw 2 0x35ddf5f 23 0x132021934012b3222021d021a16190a18021028015013]⟩,⟨2,0x293a48b3882d69cef8b4,0x1000010101112,[.raw 2 0x1ff7757 23 0x135012e012d06193d193c022b02261e1d0a1b0a12640f]⟩,⟨2,0xa2e1535437dc0adc33dc,0x111201010001,[.raw 2 0x357ddfd 19 0x193d193c022b02261e1d0a1b0a12640f013502]⟩,⟨2,0x57307668b3df1d15baa,0x111201010011,[.raw 2 0x357ddf5 23 0x1290a21201d051c051b051a05140511050d6913013a02]⟩,⟨2,0x9b341167378b91a6c27c,0x110010000211,[.raw 2 0x35f7ff5 10 0x12d0201370131013006]⟩,⟨2,0x3ed9fcbdce200572420c,0x111001210001,[.raw 2 0x357ddfd 31 0x2933d029338029337152b052a15260a942301d21d641c320e089a15013502]⟩,⟨2,0x77b45396b6adcb515df6,0x1010010000112,[.raw 2 0x1df7fd7 31 0x12c02143d0f3a19380535052e012b021e081d06190218021208111e03191b]⟩,⟨2,0x13533a49c151be7c6b778,0x110010000112,[.raw 2 0x35f7fd7 21 0x12d02053a0537052e0221021d0217021402120f11]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t406.length) := [(0x68df143084e4e7b9bee,3,40),(0x276bffe5afd812fec780,3,43),(0x23cc17c74f16c478af93a,13,46),(0x15d7ff2d6221ca22e4108,13,51),(0x3fff3e79dc886141fdce2,14,44),(0x2f89b7dfa98928c364fea,14,52),(0xcba5980766480ef95fba,15,53),(0x307a5c060673fdae54b0,16,43),(0x2686ce1cf5202d048e10,16,45),(0x19c37cb6c0bc0fea3e13e,16,53),(0x1974d93335915fe7fc244,17,17),(0x2815b096f34985557be5c,17,44),(0x2cd3fbe60002ced3cec34,17,61),(0x245bd68bd0050c58db8a,18,43),(0x2855b35bb41055055d2e,19,45),(0xd09c7614bef098396e2c,19,51),(0xbd3bb73cf6cb957cdec8,20,24),(0x7dea5cab057b7cc82c2,20,51),(0x3b3f04ce44e52e6f55ee6,20,58),(0x847874aa38b97d30fba2,21,51),(0x7584e237f4a9ebef3c30,21,56),(0xc96e6a2a28a40ae562fa,21,58),(0x11467a715f5e34b751800,22,45),(0x22573264594395a09212a,22,51),(0x4b614aada990b4cf85a3a,22,53),(0x24b071cc432572491cc50,22,56),(0x1e10ec9c65bc1c8052a,24,43),(0x1daed8d358a89d14c9d94,24,46),(0xe48a00121b4886296ca4,24,49),(0x59004dc29aef10a69d62,24,60),(0xfc1d206ce1d489a1d5b0,24,61),(0xa00e3a6f00aaf56d4c5c,25,25),(0x77d0c1deca2a992bf14,25,43),(0x13d7e2f82aa816f8983b6,25,61),(0x37559bc84350d037524,26,43),(0x211ba28b7214befb3e7f0,26,52),(0xf0841d44d121233fe8e0,27,29),(0xcaab40fdd6d6c58cced6,27,60),(0xc2221a2304ba90111234,28,29),(0x989e107bfac3e7dd32f4,29,29),(0x34f3e7b55fb1ffd1b3e4,29,32),(0x1f552fa9d02b5b36e34ec,29,47),(0x4ffb9b4941340c486d0c,30,57),(0x4b47aa87675c9baf27456,30,61),(0x2e915a4f7ca2d642d754,32,32),(0x27cc1fc3bb722fc261b6,32,48),(0x255814795ca52ee5baf42,33,51),(0x2626e6f7c97d08dfb423a,33,61),(0x12c37a407625406da7c5e,34,43),(0x31e86e0cfd73fa9355b6,35,41),(0x1c4f1ee8bb51e5cfd54,35,43),(0x9f61775d02163f58df40,38,46),(0x15389556ef279efcab63,38,55),(0x3211bc17dee4059c0fe2,38,58),(0x1af2f42684339e4ee89dc,38,61),(0x378c7d0de8828c7f14f,40,43),(0x51b512540c323566a775,40,46),(0x4270b429848690ada3f,41,58),(0x49c057ecdacc1878dd0,43,43),(0x3cfa3edb89234ffbbeb6,43,46),(0x34867ee28f798a365ca9,43,53),(0xa7a00bc13999965ef361,43,61),(0x4b540f76c66cbf137e939,44,48),(0x38fd22f7ea1582ce00a4a,46,56),(0x1239ca36f4001a47d57cb,47,47),(0x41e89df1ff80cd99d0c72,47,57),(0x1b50b25be0286bdb32f22,52,52),(0x8628896d9385da39af901,55,56),(0x8d4315f930ea35d776239,56,60),(0x2a4d4c9756550004dec1e,57,57)]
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
theorem conclusion : AffineWireTree.Solves t406 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N406

namespace W113Vega13.C08.N407
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t407
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t407.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0xc453281c086510,0x120100111100,[.raw 2 0x37df55f 30 0x2d3c05395534053328311e2f022b3820021c021804140210018c19013602]⟩,⟨2,0x10d24abca6c947a,0x1021011000011,[.raw 2 0x1f75ff5 30 0x136022d3c05395534053328311e2f022b3820021c021804140210018c19]⟩,⟨2,0x4fd4c010d0a21a,0x1000120111100,[.raw 2 0x1fdf55f 11 0x1935012b01261907013802]⟩,⟨2,0x12f2aeb03946abe,0x1000210101100,[.raw 2 0x1ff775f 26 0x13a02012901261421401d0a1c0a1b0a1a0a140a130a0d01d215]⟩,⟨2,0x1d59a336b7451e,0x1011010200001,[.raw 2 0x1d77ffd 12 0x1390134012e06013c020604]⟩,⟨2,0x15eae719d45fbe0,0x1001010110012,[.raw 2 0x1f775f7 26 0x4b3c019634062b01290196220a1a78191e181e14039013013202]⟩,⟨2,0x2006dfe4e2224d2,0x110010000211,[.raw 2 0x35f7ff5 8 0x12d020131020604]⟩,⟨2,0x9bfe0bfd28ae78,0x1002100111100,[.raw 2 0x1fdf55f 6 0x13102013802]⟩,⟨2,0x1b2a3cacd332262,0x1000120101100,[.raw 2 0x1fdf75f 29 0x13a02053c3c380530012b05270c20041d041a02190a18100d14014619]⟩,⟨2,0x1a5ff8b289b8ec,0x10110200100,[.raw 2 0x3dd7fdf 12 0x13902013c0138012e020c08]⟩,⟨2,0x612ba1ca338cda,0x100100111102,[.raw 2 0x37df55f 32 0x5a3c053a283905372d331932032b012a021b081a02161c12061101821b013602]⟩,⟨2,0x36819453cf4ccc,0x1101001211011,[.raw 2 0x177dd75 12 0x13c0138012e020c08013902]⟩,⟨2,0x815230732c813a,0x111201010001,[.raw 2 0x357ddfd 29 0x4b3a01af3701af336432042b042a04280b2602a21d2818058a15013502]⟩,⟨2,0x9622c7daecf9d6,0x111201011001,[.raw 2 0x357dd7d 35 0x2de3301c83202de2e0e280b261e211e1f03d61d6e181e141e1107b603099719013b02]⟩,⟨2,0x1cd5ddedee55a4a,0x1010010000112,[.raw 2 0x1df7fd7 27 0x12c02373c283a6438372f322e022b121d021b0217181214116e17]⟩,⟨2,0x6a6d1bcfb06778,0x111021010011,[.raw 2 0x357ddf5 29 0x53c3c380530012b05270c20041d041a02190a18100d14014619013a02]⟩,⟨2,0x4fd6de477dea12,0x1001001210001,[.raw 2 0x1f7ddfd 28 0x1370202ac3c1939323801fa33092901281927641e6414141004d815]⟩,⟨2,0x60cfc85386ea70,0x100100110102,[.raw 2 0x37df5df 29 0x7d3c643b7d39643701e133062b012a281d3213321101fa150136020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t407.length) := [(0xdc9c1c1df4b24c,3,40),(0x33179e74742a92,3,41),(0x1c08d74bf40e050,3,43),(0x2b9ad8729c27418,13,35),(0x3a3125e0dd2adb0,13,46),(0x64373a448a074c8,13,51),(0x5201c1607f5957a,14,44),(0x351e395e24461b8,15,58),(0x2f4ee20e189b2e8,15,60),(0x7659488d90b6fe,16,51),(0x1037d7654cae292,16,58),(0x3d0eb620a3ecde2,16,60),(0x7635e5a4ca0996,17,44),(0x39244fbfaebd5a4,17,54),(0x30f3d48db7fb37c,17,60),(0x1961bd6cb5d70ec,18,29),(0xf1e00ae25a0610,19,60),(0x2e61dad255d16e0,20,53),(0x758bb1baf447362,20,56),(0x2ccfa41e8cc657a,20,58),(0x4528dec252fa10c,21,35),(0x13ff34e15e3a17c,21,60),(0x149143d1450b824,22,60),(0x22d5329fe1f2cdc,24,46),(0x6bd2cd1d5955be,24,49),(0x1b77bf1687547c8,24,55),(0x1b48d43562a8e10,24,57),(0x17902e1780881a4,25,35),(0x1041487d39ab2c,26,35),(0xfad510acc367a8,29,29),(0xaac05bfbddfea0,29,30),(0x16380c55a656dd4,29,32),(0x10d6451862f1d64,29,43),(0x498a9bab16db598,29,56),(0x20446d316c4d700,29,57),(0x5bbfabea2bf5b4,30,35),(0x1757e87b7fc65a0,31,35),(0x2195ca81c328340,32,47),(0xede6332b73bf62,32,51),(0x1796af5c58956ca,32,56),(0x21f315b532e6520,32,60),(0x17bf26dbe9019d8,33,51),(0x19f2ecb85e317a8,33,60),(0xd4911d2e0718e,35,38),(0x98ad39430f8174,35,40),(0x9d8a267f2702ac,35,41),(0x308a5d40664939e,35,43),(0x26bc487a742d61,38,46),(0x84f57f871cbaef,38,55),(0x40371d0757dff9,38,60),(0x1a46a3f9f4776a8,39,46),(0x29702fb270794a,39,49),(0x2b21a087d0bdee,40,58),(0xc93aa6a4965a0,40,60),(0x12772f4f17654a,41,58),(0x3c6736a940f6f,43,43),(0xb1ea86d1fbe0ec,43,52),(0x2645c23c589f64e,43,58),(0x3571eaf50257d99,44,51),(0xc4f5258e8f568d,45,50),(0x4360bcb175208d7,46,52),(0x664472b3bf456f1,46,56),(0x64a68bb427c9c49,46,60),(0x81f8b862d843508,47,47),(0x5492bc7e8ab0d72,48,49),(0x43b9cc71f4bb717,49,49),(0x17d90ad30d1f965,49,59),(0x3da483295621405,50,51),(0x236c12a7ef2ae52,52,53),(0x9b0ab66afb083eb,52,56),(0x4d288bf95237fda,52,58),(0x28b2ffe42694878,55,56),(0x902c58a13164bd,55,60),(0x3ab55136bf0b0ae,57,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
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
theorem conclusion : AffineWireTree.Solves t407 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N407

namespace W113Vega13.C08.N412
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t412
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t412.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x2d66a5ba3264701a8dab2a,0x10110201100,[.raw 2 0x3dd7f5f 23 0x12f020a3a052d052c2823021d02190a130411020d2813]⟩,⟨2,0x17da15fc5800c9dde14ab6,0x1000100121100,[.raw 2 0x1fdf75f 17 0x13702053905330220021d0219040d0a0d]⟩,⟨2,0x207b1689f8b5d86510aa68,0x100100111200,[.raw 2 0x37df57f 10 0x13602012c0209020606]⟩,⟨2,0x512c06ebac75e86d208ea,0x2111010000011,[.raw 2 0x3577ff5 8 0x134020137020604]⟩,⟨2,0x469f03b9363fd41268340,0x111011020011,[.raw 2 0x3575ff5 17 0x53905330220021d0219040d0a0d013702]⟩,⟨2,0x171f323171743ca6544568,0x110010000211,[.raw 2 0x35f7ff5 8 0x12d020131020604]⟩,⟨2,0xcd8cccd6969834a7e6f24,0x1011010000211,[.raw 2 0x1d77ff5 10 0x12c0209040136020604]⟩,⟨2,0xe39d8b6db927ddcc771a4,0x110010000112,[.raw 2 0x35f7fd7 19 0x12d02053705320a2e021d041702140213140f]⟩,⟨2,0x96a9af546c069b5fd0f50,0x1101001011012,[.raw 2 0x177dd77 11 0x13a02192f012b012a1907]⟩,⟨2,0x133ccd57870ad00a6b2e3a,0x1101001012011,[.raw 2 0x177ddf5 6 0x13a02012f02]⟩,⟨2,0x870b4d40c4a9b4cf071ee,0x1001010110012,[.raw 2 0x1f775f7 22 0x19636019634062b01290a1a78193c1402c50f013202]⟩,⟨2,0x55e4aaadb867dfc65bad2,0x1010010000112,[.raw 2 0x1df7fd7 17 0x12c02053905330220021d021904120a0d]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t412.length) := [(0x5446835d1bdc82e1a3ea8,6,42),(0x8eda54a97e0b4f9bf266,13,43),(0x86603e62c969bd8c8d94c4,13,47),(0x17148120ef7e6c516ce230,13,56),(0x26a8d7a10bb4a6e80cc14,14,53),(0x4c41063f0bc5761da5e10,14,58),(0x354cb47f96dc7cfdbf2d06,16,58),(0x17a831d21b71fc9081e1f0,17,35),(0x16782c846d3b37c17537fe,17,53),(0x242aaa1183406c55bf6d20,18,29),(0x10eda4f6b45c893d4a83fc,18,35),(0x12dc2ab0f4e54f99b1c884,19,35),(0x192608206f765e4f8deb4,20,20),(0x326006da2aa6b194d7f11a,20,44),(0x3a9baa831a7d98cdb0278,20,52),(0x45bc06f5f8e96b412e5030,20,56),(0x6fad6ea666fd1f1e2f2be,20,57),(0xcc7f814f29647d7311d32,22,53),(0x141ad6f0db2e1e27c99038,23,29),(0x71807f7beb90b0390bedb8,23,35),(0x103852ff46a55b04c49056,23,58),(0x7e0644602380f957bd87ce,24,46),(0x228a2dff14986a838a1b5e,24,55),(0x476eeb647756e1808f94,24,58),(0xb85f2502eabab20b7a4e8,25,25),(0x140a15302c429a54971588,25,35),(0x9514b1123c5165b2dbb2,25,40),(0xa7978aebc8cd118c0844,25,43),(0x2d5a04caf3eaad035dd938,25,46),(0x2d079ac3ae357d0576cf2,25,51),(0x1993f760610031ba9c733e,25,52),(0x1179914eea3f7d8c2c4e1e,26,58),(0x106a34f024f85047593b44,27,29),(0x5c3628d0f50bcea249a40,29,29),(0x287bd71102964caaafb74,29,31),(0x3444a6a8a16cedfd1f786,29,40),(0x96c0da4f42dfbb822dec,29,42),(0x1c2ab0b1ab20cd0f4c53f0,29,50),(0x46b4574906f98032a0b16e,29,57),(0x7988c54786d4de06a54700,31,35),(0x5a8635cf79177c7a29ca80,31,58),(0x1989a43540794658e6f44,32,32),(0x5a6fdda0e91133e004e1f4,32,36),(0xeb9d66cb35342200c507a,32,54),(0x48dc76cd779ac3eed24dac,32,56),(0x1ba300f66dddba310004a,35,42),(0xf605ff118945ce68bdb42,35,43),(0x1403c506f6b3fce51172d4,36,43),(0x3a0f5bb79180b08da55b16,37,57),(0x4581ce833dadf5bb4e380,38,47),(0x121155f195decc91473e1,38,55),(0x3cf8c079ca4d771e719e,38,56),(0x2815a38a38e96f4069f,40,43),(0x73be2b68f560e6ddfd2b0,40,44),(0xf3c29cf29c80058bda1a3,40,47),(0xd7e22f386b7866064601,40,56),(0xdd4092ad0012204cc7b87,40,58),(0x2cb42d517477e2c8a57b6,41,46),(0xa457362969222385aa3,42,42),(0x638915065fb392ec70347,42,44),(0x6fcd29c52325dd322a740,42,53),(0x43b5b0bdd595e0ec96adc,42,57),(0x48bc6297641217f48cb00,42,58),(0xbf256494d33fb7039ef2e,43,52),(0x3c872a40b52151cfd634b,43,55),(0x9fc270458d2e269ebc86b,43,56),(0xee82d69b32d7098621b0ec,44,50),(0x148007c2c5a9e03cdaa60c,44,51),(0x7877ba6192e711950c97e3,44,52),(0xb39148d7cc9f8b208d5dd3,44,57),(0x3300b668e106a8a44345d1,46,56),(0x1498fad69bce193867a674c,47,47),(0x8b4d4571d94df9bafbcfa,47,56),(0x15d2badd1cb3b540f2e743,50,53),(0x1221fbe8d5c9f3c7dc67c,52,57),(0x87ce842d4b98c7d356d439,53,57),(0x862b4f656700eb05db042f,54,55),(0xdb0217c32b8b57f8828dd,55,56),(0x5e48664c08756d18d5fc53,57,58),(0x66307ddfa2daecfa41299b,58,58)]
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
theorem conclusion : AffineWireTree.Solves t412 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N412

namespace W113Vega13.C08.N413
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t413
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t413.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,46503,0x1211011000011,[.raw 2 0x1d75ff5 8 0x134020604013602]⟩,⟨2,0x26d9f,0x1000100121100,[.raw 2 0x1fdf75f 17 0x13702053905330220021d0219040d0a0d]⟩,⟨2,0x4b1da,0x10110200100,[.raw 2 0x3dd7fdf 10 0x13a02012e020b020106]⟩,⟨2,0x2b34b,0x110010000211,[.raw 2 0x35f7ff5 8 0x12d020131020604]⟩,⟨2,0x1c9e8,0x1011010000211,[.raw 2 0x1d77ff5 10 0x12c0209040136020604]⟩,⟨2,0x2105e,0x100100111200,[.raw 2 0x37df57f 10 0x13602012c0209020606]⟩,⟨2,17089,0x1001010110012,[.raw 2 0x1f775f7 22 0x19636019634062b01290a1a78193c1402c50f013202]⟩,⟨2,39938,0x1101001211011,[.raw 2 0x177dd75 10 0x12e020b020106013a02]⟩,⟨2,204,0x1010010000112,[.raw 2 0x1df7fd7 17 0x12c02053905330220021d021904120a0d]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t413.length) := [(1145,0,0),(4178,0,1),(2808,0,2),(3186,0,3),(3597,0,4),(3349,0,5),(3769,0,6),(3607,0,7),(4413,0,8),(3749,0,9),(2865,0,10),(2049,0,11),(3555,0,12),(199,1,1),(2411,1,2),(4129,1,3),(3945,1,4),(1945,1,5),(1803,1,6),(3263,1,7),(2141,1,8),(2870,1,9),(4282,1,10),(4692,1,11),(3371,1,12),(85701,1,25),(0xe8e51,1,36),(0x6edee,1,53),(0xc3c1e,1,58),(2001,2,2),(2304,2,3),(2375,2,4),(3618,2,5),(3855,2,6),(2899,2,7),(3791,2,8),(3293,2,9),(4302,2,10),(2288,2,11),(2580,2,12),(1434,3,3),(2271,3,4),(2986,3,5),(3503,3,6),(5007,3,7),(2237,3,8),(4491,3,9),(3470,3,10),(3468,3,11),(3720,3,12),(0x9114c,3,25),(0x5e048,3,27),(0xe88fa,3,51),(0xd821e,3,53),(0x1f80e,3,54),(0x656eb,3,57),(1313,4,4),(3224,4,5),(3662,4,6),(5060,4,7),(1762,4,8),(3486,4,9),(3762,4,10),(3210,4,11),(2846,4,12),(1695,5,5),(3010,5,6),(2755,5,7),(3249,5,8),(2549,5,9),(3901,5,10),(3033,5,11),(2614,5,12),(1425,6,6),(2084,6,7),(3118,6,8),(1932,6,9),(3456,6,10),(3600,6,11),(2928,6,12),(0x34ba38,6,35),(0xd085a,6,52),(0xdd36a,6,56),(937,7,7),(3566,7,8),(2050,7,9),(1625,7,10),(4601,7,11),(3869,7,12),(519,8,8),(2953,8,9),(4386,8,10),(4172,8,11),(2382,8,12),(1894,9,9),(2304,9,10),(4744,9,11),(4030,9,12),(0xc1870,9,53),(947,10,10),(2704,10,11),(3011,10,12),(1096,11,11),(4303,11,12),(15759,11,29),(2035,12,12),(12859,14,52),(0xd95a8,14,53),(0x2f910,16,57),(0x351f9,17,46),(55797,19,29),(97169,21,56),(0x193a8,23,44),(0x59429,23,56),(0xc0aa4,24,35),(0x385c7,24,46),(25616,24,56),(0x2daf8,25,29),(0x8be26,25,35),(18591,25,44),(0xc6ba6,25,46),(82941,25,55),(0x2b000,27,29),(0x1e248,27,44),(0x665f3,27,46),(0xd3fa8,29,36),(3755,29,40),(2867,29,41),(4823,29,42),(13372,29,43),(0xc39f2,29,51),(0x61e47,29,52),(70114,29,58),(0x31a6c,30,57),(0xa9bab,32,56),(0x6d3a71,35,36),(61695,35,43),(0xfdbb5,35,51),(0x10cc04,36,44),(0x2fa629,36,46),(0x1a8d38,36,56),(0xc7c7b,37,44),(48935,43,52),(87796,43,53),(643,43,55),(23166,43,56),(0x33fad,44,48),(0x191401,44,51),(0x138939,44,52),(0x4d82c,44,57),(0xa7f0a,44,58),(0x7b26c,45,46),(0xe2bac,46,51),(0x5d742,46,52),(0x65182,46,57),(0x66273,48,58),(0x5dc6d,51,52),(0x7b026,51,55),(0x1a8218,52,57),(0x5f8cc,53,57),(0x10017b,55,58),(0x4c717,56,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(48644,![1,2,2,0,-2,-1,2,-3,-1,0,-2,4,3]),(290,![3,-25,30,-11,2,7,18,-31,15,-40,13,-15,-14]),(645,![19,40,13,14,-4,-1,-3,-24,-18,-5,-40,36,14]),(742,![21,-24,-20,14,-7,-19,-4,23,-40,7,19,32,4]),(133,![10,25,14,17,-28,-14,-4,-20,-4,40,-24,27,32]),(446,![21,7,-32,23,33,-18,-6,20,-32,-34,-17,40,14]),(72,![18,-40,14,8,-2,-11,-19,-26,-4,-4,13,11,-5]),(1523,![19,-1,1,-30,-33,-5,3,28,-40,7,25,5,-3]),(1220,![3,40,-4,16,-4,-15,8,-3,-13,9,-32,37,40]),(351,![26,-38,-11,14,22,-14,-16,-4,-33,-38,8,40,-5]),(1583,![11,3,-11,-20,-33,0,6,39,-40,25,21,9,-8])]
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
theorem conclusion : AffineWireTree.Solves t413 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N413

namespace W113Vega13.C08.N414
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t414
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t414.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,98997,0x110010000211,[.raw 2 0x35f7ff5 8 0x12d020131020604]⟩,⟨2,0x1d9d3,0x1010010000211,[.raw 2 0x1df7ff5 10 0x12c0201360209020606]⟩,⟨2,0x20b50,0x1000100111200,[.raw 2 0x1fdf57f 10 0x13702012d0209020606]⟩,⟨2,90178,0x1000100121100,[.raw 2 0x1fdf75f 19 0x13702053805330220021d0419020d0a090a0f]⟩,⟨2,0x1e674,0x110010000112,[.raw 2 0x35f7fd7 19 0x12d02053705320a2e021d041702140213140f]⟩,⟨2,44899,0x2000110101110,[.raw 2 0x3fd7757 8 0x135020139020904]⟩,⟨2,0x1c0c1,0x20110101100,[.raw 2 0x3fd775f 10 0x12f0201390209020106]⟩,⟨2,51297,0x2111001010001,[.raw 2 0x357ddfd 8 0x139020904013502]⟩,⟨2,0x221cb,0x1121001010011,[.raw 2 0x177ddf5 10 0x1390209020106012f02]⟩,⟨2,80226,0x1001010110012,[.raw 2 0x1f775f7 22 0x19636019634062b01290a1a78193c1402c50f013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t414.length) := [(12567,0,0),(26224,0,1),(26917,0,2),(26040,0,3),(26641,0,4),(25104,0,5),(26737,0,6),(25584,0,7),(25449,0,8),(26205,0,9),(26263,0,10),(26767,0,11),(27188,0,12),(13001,1,1),(26313,1,2),(26064,1,3),(25702,1,4),(26078,1,5),(26166,1,6),(25905,1,7),(26044,1,8),(26084,1,9),(26049,1,10),(25936,1,11),(26092,1,12),(0xed9cc,1,14),(0xa91bf,1,17),(0x339416,1,52),(13752,2,2),(26036,2,3),(24238,2,4),(26107,2,5),(26902,2,6),(25025,2,7),(26241,2,8),(26392,2,9),(26122,2,10),(25518,2,11),(26059,2,12),(12996,3,3),(26003,3,4),(26041,3,5),(26077,3,6),(26011,3,7),(26014,3,8),(26061,3,9),(26023,3,10),(26027,3,11),(26037,3,12),(0x5d9ea,3,18),(0xd8d50,3,29),(0x28ba2,3,46),(0x69841,3,50),(0x1b4b4e,3,53),(13164,4,4),(27031,4,5),(24816,4,6),(27019,4,7),(26688,4,8),(25684,4,9),(25756,4,10),(25486,4,11),(24663,4,12),(12712,5,5),(26173,5,6),(26131,5,7),(25496,5,8),(26005,5,9),(26133,5,10),(26682,5,11),(26788,5,12),(13260,6,6),(25371,6,7),(26298,6,8),(26272,6,9),(26068,6,10),(25602,6,11),(25907,6,12),(0x3bd21a,6,35),(0x4102e,6,52),(83199,6,56),(13403,7,7),(25967,7,8),(25755,7,9),(25969,7,10),(26259,7,11),(25818,7,12),(12810,8,8),(26064,8,9),(26152,8,10),(26539,8,11),(26708,8,12),(13079,9,9),(26086,9,10),(25962,9,11),(26115,9,12),(0x3f017,9,57),(13019,10,10),(25910,10,11),(25913,10,12),(12748,11,11),(25191,11,12),(12549,12,12),(0xc6da1,13,46),(41210,14,44),(0x225e7,17,56),(0xb8f33,18,35),(0x1eb7e,18,44),(36045,18,46),(48,20,54),(20955,23,29),(0x32b51,23,35),(0x50e0a,23,46),(0x3fb7e,24,46),(0x2e6df,25,29),(10984,25,30),(0x4e196,25,35),(0x1d7d9,25,44),(0x7308f,25,47),(0x39e1c,25,50),(0x78659,25,53),(69397,25,56),(59161,25,57),(63066,27,35),(0x1ac75,27,56),(0x2168d,29,29),(0x9584a,29,36),(9018,29,40),(2589,29,43),(38899,29,46),(0x7d5b0,29,47),(0x5072d,29,48),(0x4ac6b,29,51),(0x471d8,29,54),(0x2c5db,29,57),(0x5012c,30,47),(0x40c04,30,51),(0x18a68b,35,47),(25301,35,50),(0x2d1a2,35,51),(0xc43a7,35,53),(0x13351e,35,54),(931,40,46),(7610,42,56),(23817,43,46),(36788,43,52),(70365,43,53),(23601,43,57),(26276,44,50),(0xaaef0,44,51),(0x47ef3,44,52),(0x3a776,44,53),(0xcdbcf,45,52),(0x81421,45,57),(0x88af4,46,52),(0x167995,46,56),(0xa2a75,46,57),(0x2b4d0,47,47),(0x1478ff,47,51),(0x100586,47,53),(0x11b770,50,56),(95506,51,51),(0x99f5c,51,57),(13218,52,54),(0x116ad7,53,56),(0xf542f,54,55),(0x48f6f,54,56),(0x96ad4,54,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(695,![39,-3,-16,0,-37,31,-15,4,25,-2,-6,-29,-40]),(540,![12,7,40,0,-34,-7,26,-28,0,10,4,-5,11]),(21670,![1,2,0,0,0,-1,-4,-1,0,2,-1,1,2]),(12832,![3,-2,-1,0,-2,-2,0,2,-4,1,3,1,0])]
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
theorem conclusion : AffineWireTree.Solves t414 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N414

namespace W113Vega13.C08.N415
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t415
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t415.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x289a8,0x1000100121100,[.raw 2 0x1fdf75f 19 0x13702053305300a23041d02190218020d0a0f]⟩,⟨2,4240,0x1211011000011,[.raw 2 0x1d75ff5 10 0x1380134013006013602]⟩,⟨2,0x3254d,0x1000210101110,[.raw 2 0x1ff7757 21 0x13502193819331932012b01261925281d0a186411]⟩,⟨2,26555,0x200100111100,[.raw 2 0x3fdf55f 10 0x1360201380134013006]⟩,⟨2,24759,0x100100111200,[.raw 2 0x37df57f 12 0x1360201380130012c020908]⟩,⟨2,86631,0x1011010000211,[.raw 2 0x1d77ff5 12 0x12c02090401380136013006]⟩,⟨2,9866,0x10110201100,[.raw 2 0x3dd7f5f 10 0x12f020138020b020106]⟩,⟨2,0x1e6e4,0x110010000211,[.raw 2 0x35f7ff5 10 0x12d0201380131013006]⟩,⟨2,83391,0x110010000112,[.raw 2 0x35f7fd7 19 0x12d02053705320a2e021d041702140213140f]⟩,⟨2,51076,0x1001010110012,[.raw 2 0x1f775f7 22 0x19636019634062b01290a1a78193c1402c50f013202]⟩,⟨2,25163,0x1001001210001,[.raw 2 0x1f7ddfd 25 0x138020a360a34052d0a27081e021d021c021a021804102315]⟩,⟨2,0x18998,0x1101001210011,[.raw 2 0x177ddf5 10 0x138020b020106012f02]⟩,⟨2,4805,0x1001002110001,[.raw 2 0x1f7f5fd 6 0x13802013002]⟩,⟨2,15209,0x1010010000211,[.raw 2 0x1df7ff5 12 0x12c02013801360130020908]⟩,⟨2,70433,0x111201010001,[.raw 2 0x357ddfd 21 0x193819331932012b01261925281d0a186411013502]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t415.length) := [(6262,0,0),(13034,0,1),(13234,0,2),(12893,0,3),(12423,0,4),(13017,0,5),(12941,0,6),(13463,0,7),(12524,0,8),(12329,0,9),(13096,0,10),(12885,0,11),(12634,0,12),(6506,1,1),(12692,1,2),(12787,1,3),(12775,1,4),(12949,1,5),(12905,1,6),(12899,1,7),(12364,1,8),(12887,1,9),(12668,1,10),(12945,1,11),(12928,1,12),(0x30c0c2,1,48),(0x2765a2,1,52),(0x73b3c,1,56),(6231,2,2),(12790,2,3),(13221,2,4),(12729,2,5),(12851,2,6),(12169,2,7),(12816,2,8),(13231,2,9),(12460,2,10),(12941,2,11),(13014,2,12),(6390,3,3),(12926,3,4),(12787,3,5),(12766,3,6),(12804,3,7),(12782,3,8),(12831,3,9),(12786,3,10),(12773,3,11),(12829,3,12),(0xfa104,3,17),(0x691e2,3,23),(0x5fe21,3,25),(0x2ae717,3,36),(30243,3,38),(1330,3,40),(0x1ad1ae,3,52),(0xbcb69,3,56),(6299,4,4),(12809,4,5),(12840,4,6),(13036,4,7),(13154,4,8),(12476,4,9),(13103,4,10),(12804,4,11),(12639,4,12),(6516,5,5),(12810,5,6),(13228,5,7),(12216,5,8),(12717,5,9),(12783,5,10),(12774,5,11),(12762,5,12),(6423,6,6),(12864,6,7),(12653,6,8),(12824,6,9),(12749,6,10),(12830,6,11),(12865,6,12),(38919,6,43),(6481,7,7),(11921,7,8),(13046,7,9),(12545,7,10),(12870,7,11),(12749,7,12),(7128,8,8),(13200,8,9),(12902,8,10),(12669,8,11),(12917,8,12),(6339,9,9),(13061,9,10),(12722,9,11),(12883,9,12),(0x7f3dc,9,44),(0x1376ee,9,53),(6350,10,10),(12773,10,11),(12832,10,12),(6433,11,11),(12905,11,12),(6499,12,12),(0x242b6f,12,35),(0x43741,13,46),(0x8c7a1,13,53),(0x1a087,13,56),(72607,14,35),(33066,17,35),(78215,17,44),(93198,24,35),(87750,24,44),(0x1eef3,24,46),(1574,24,47),(0x3994b,24,53),(0x57d12,24,56),(0x1abfc,25,44),(0x65df9,25,46),(38032,25,48),(51895,25,50),(0x4175a,25,53),(0x2801c,29,29),(36764,29,37),(21244,29,46),(75821,29,47),(0x1b328,29,50),(0xd13b4,29,51),(0x1e8be,29,54),(0x14ff48,29,56),(5733,30,43),(454,32,43),(0x51065,32,51),(0x2b5d53,35,36),(79883,35,38),(0x3a1bc,35,48),(0x26cae,35,50),(0x61d14,35,51),(0x1586f0,35,53),(0x49dd0,35,55),(0x36774f,35,56),(1356,36,43),(9610,36,51),(2984,37,43),(18109,38,47),(4178,43,50),(45861,43,52),(7788,43,56),(0x10dac3,44,51),(0x1b4503,44,53),(0x2994c,44,54),(0x5a547,44,56),(0x1fd6c6,45,52),(0x3172b,45,56),(0x1b6ef1,46,51),(0x15aea4,46,52),(0xacb80,47,51),(0xacd8d,47,55),(0x450a3,51,51),(0xd7a8d,54,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x1edcd,![1,2,1,0,2,-1,1,-2,-1,-4,-2,2,2]),(7461,![1,-4,1,0,0,-1,3,-1,-1,-1,3,1,-3]),(336,![25,-11,-31,0,25,-4,2,-40,8,29,-17,6,4]),(896,![8,-22,-40,0,15,9,-16,27,16,-1,24,-30,-40]),(59738,![0,0,1,0,-3,-2,0,2,0,3,2,-4,3]),(301,![8,12,1,0,-8,16,2,29,-40,-13,-1,1,-4])]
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
theorem conclusion : AffineWireTree.Solves t415 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N415

namespace W113Vega13.C08.N417
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t417
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t417.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x56839ff1643fe40c,0x1211011000011,[.raw 2 0x1d75ff5 13 0x1380137012c01250209013602]⟩,⟨2,0x334a3fcdaf1dd8c,0x110011000211,[.raw 2 0x35f5ff5 8 0x12d020604013102]⟩,⟨2,0x3f36819a4e5ae9cc,0x1011010000211,[.raw 2 0x1d77ff5 12 0x1370131012c060136020604]⟩,⟨2,0xf3a92dcd110f30bc,0x110010000211,[.raw 2 0x35f7ff5 8 0x12d020131020604]⟩,⟨2,0xad561f6a586e5754,0x10110201100,[.raw 2 0x3dd7f5f 23 0x12f020a38052d052c2823021d02190a130411020d2813]⟩,⟨2,0x6e9381ba6df1bde0,0x1200100111100,[.raw 2 0x1fdf55f 8 0x136020c04013702]⟩,⟨2,0x9d2d2c54d7d9a224,0x100100111200,[.raw 2 0x37df57f 12 0x1360201370131012c020608]⟩,⟨2,0x88fef7162e4356c,0x100101111200,[.raw 2 0x37dd57f 12 0x13602060401370131012c06]⟩,⟨2,0x43e0b5b0cabf4578,0x1002100111100,[.raw 2 0x1fdf55f 6 0x13102013702]⟩,⟨2,0x65c29b331b782fa0,0x111021010001,[.raw 2 0x357ddfd 11 0x1937012b01261907013502]⟩,⟨2,0x6dfea9ef155285d0,0x1101001210011,[.raw 2 0x177ddf5 23 0xa38052d052c2823021d02190a130411020d2813012f02]⟩,⟨2,0x21cc1181336e93cc,0x1101001012011,[.raw 2 0x177ddf5 6 0x13802012f02]⟩,⟨2,0x105c310565ed1680,0x1101001011012,[.raw 2 0x177dd77 11 0x13802192f012b012a1907]⟩,⟨2,0x51e59c6bd7ae7858,0x1010010000112,[.raw 2 0x1df7fd7 21 0x12c020a370f360a2e0527021d021b021704121411]⟩,⟨2,0x269fe528c72431b4,0x1000120101110,[.raw 2 0x1fdf757 11 0x135021937012b01261907]⟩,⟨2,0x45e3a70dd2e28154,0x1001010110012,[.raw 2 0x1f775f7 22 0x19636019634062b01290a1a78193c1402c50f013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t417.length) := [(0x3aecadf472d891d88,1,52),(0x2fa930a1148504bc,3,43),(0x1acc272a3eb40c6a4,6,52),(0x311044d26c1d604c8,9,53),(0xe506e55bd03431c,13,43),(0x39b6556b433ee560,13,46),(0x1f3c0ee6f27ebf45c,13,47),(0x1f74ed4a691055ce,13,56),(0x78de35b708428ff0,14,46),(0x6a39bbf19509fda8,14,55),(0x9b29328ca42b511a,16,56),(0xc027df56491c92f8,17,35),(0xb2a6d9266e00ede0,17,44),(0x76087dd2827db508,18,29),(0x1dff4d935fb0f6820,18,35),(0x16a9aff37e392a150,18,44),(0x234a0fbe1f0dd4f8c,18,56),(0x4dcceb70ae949b00,19,56),(0x138a54a7ce118d7c4,20,44),(0x82dd7751e1265ccc,20,49),(0x1d3c300066850f51c,20,53),(0x52764ab5ef71aff8,20,55),(0x1f106b2bea1bcc580,21,55),(0x106b5c4fbbd6c2f38,23,29),(0x41398e5eaee81528,24,44),(0x3531354176109d6f8,24,46),(0x100f08236a6b5698,25,25),(0x21444a23726ea740,25,29),(0xca06d543fd035c40,25,35),(0x1e103d2fdd3b55510,25,46),(0xc803ae22b91b34,25,49),(0x6c899e73058eda5c,25,52),(0x5f9b6af85f3ea84c,25,55),(0x295e4217c93224fe,26,56),(0x49be4cb0760716f8,27,29),(0x75f3bd57f40027e2,28,56),(0x27dd5697a97086d0,29,29),(0x14b68e1a6b3a8f20,29,31),(0x60719454b40b34,29,43),(0x6755274707eb0b4,29,46),(0x1f1f0053290ff5ef0,29,50),(0xe3983b6522aa44a4,29,53),(0xbc29a8d568436940,29,54),(0xb9602f1b16b9dfc8,29,55),(0x1e261eb7bb36ac330,30,56),(0x1502faf24738347ea,31,56),(0x83ea92debca9bb58,32,32),(0x2a921d4756bc3c8,32,43),(0x103700d4514be5ac,32,51),(0xe8996aa108d10b7d0,35,36),(0x8f0b68ec564bf140,35,43),(0x389a5441355e7c99c,35,50),(0xa8afb6114763b804,36,43),(0x269dfa6e6e114c340,36,47),(0xaac4db480a9286ea4,36,54),(0x13fe3c2670981fae,38,46),(0x5627e2abf528487e,40,47),(0x2d544f7f88686397,40,56),(0x8b996508daf1ba4,42,44),(0x41a8eb2513725b7e,42,53),(0x3aadacb0e83b35c,43,47),(0x6d530a2fcd813a5e,43,52),(0xb2c1688526a7426,44,49),(0x4c4cc272a38a81eec,44,50),(0x33fc4dc9a6b95c68c,44,51),(0x1a56eed0363295b4e,44,52),(0x6e14fef86d0833046,44,53),(0x43fc028676a1bdaa2,44,55),(0x26ce9b40614c7a2aa,45,46),(0x1c33fa5f2354d950,46,48),(0x4753385b0e1758b76,46,53),(0xc44488e0521709fc,46,54),(0x9cb187542e680cc72,47,47),(0x2a6a02f77f3da48da,49,53),(0x2141348462f5f0dd9,51,56),(0x1f0a59744b1fed434,55,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t417 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N417

namespace W113Vega13.C08.N418
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t418
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t418.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x375760b,0x1200100111100,[.raw 2 0x1fdf55f 8 0x136020c04013702]⟩,⟨2,0x39867be,0x200100111100,[.raw 2 0x3fdf55f 8 0x136020134020604]⟩,⟨2,0x3cc1c3d,0x100100111200,[.raw 2 0x37df57f 12 0x1360201370131012c020608]⟩,⟨2,0x41223a2,0x1211011000011,[.raw 2 0x1d75ff5 8 0x134020604013602]⟩,⟨2,0x839398c,0x1000120101110,[.raw 2 0x1fdf757 11 0x135021937012b01261907]⟩,⟨2,0x10eeb10,0x1011010000211,[.raw 2 0x1d77ff5 12 0x1370131012c060136020604]⟩,⟨2,0x83fc627,0x110010000211,[.raw 2 0x35f7ff5 8 0x12d020131020604]⟩,⟨2,0xe5b293,0x1000120111100,[.raw 2 0x1fdf55f 11 0x1935012b01261907013702]⟩,⟨2,0x5188966,0x1002100111100,[.raw 2 0x1fdf55f 6 0x13102013702]⟩,⟨2,0x267aff3,0x10110200100,[.raw 2 0x3dd7fdf 10 0x13802012e020b020106]⟩,⟨2,0x941fef,0x10110200110,[.raw 2 0x3dd7fd7 10 0x138020104012e020b04]⟩,⟨2,0x4e33eff,0x111021010001,[.raw 2 0x357ddfd 11 0x1937012b01261907013502]⟩,⟨2,0x3e44a90,0x1101001211011,[.raw 2 0x177dd75 10 0x12e020b020106013802]⟩,⟨2,0x18c226c,0x1001010110012,[.raw 2 0x1f775f7 22 0x19636019634062b01290a1a78193c1402c50f013202]⟩,⟨2,0x52e509a,0x1010010000112,[.raw 2 0x1df7fd7 21 0x12c020a370f360a2e0527021d021b021704121411]⟩,⟨2,0x15d36c7,0x1101001211001,[.raw 2 0x177dd7d 10 0x12e020b040138020104]⟩,⟨2,0x14d825d,0x1001001211001,[.raw 2 0x1f7dd7d 23 0x12e020a3805370536052d021d0219021104100a010f13]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t418.length) := [(0x7e71b,0,0),(0xfcf96,0,1),(0xfcec7,0,2),(0xfceee,0,3),(0xfce13,0,4),(0xfce4f,0,5),(0xfcf17,0,6),(0xfcf72,0,7),(0xfcfe2,0,8),(0xfd0d5,0,9),(0xfceb4,0,10),(0xfcdc9,0,11),(0xfce7f,0,12),(0x7e96c,1,1),(0xfcbf7,1,2),(0xfcfec,1,3),(0xfccad,1,4),(0xfce37,1,5),(0xfcf0f,1,6),(0xfd174,1,7),(0xfcf18,1,8),(0xfd25d,1,9),(0xfccca,1,10),(0xfcf6b,1,11),(0xfcf2d,1,12),(0x18dfb6a8,1,50),(0xf53c70,1,51),(0x4bc97784,1,52),(0x7e768,2,2),(0xfce16,2,3),(0xfcf25,2,4),(0xfceed,2,5),(0xfcdfd,2,6),(0xfced1,2,7),(0xfd17a,2,8),(0xfce7a,2,9),(0xfd0ac,2,10),(0xfcabc,2,11),(0xfce09,2,12),(0x7e796,3,3),(0xfce82,3,4),(0xfcea4,3,5),(0xfcedc,3,6),(0xfcf7e,3,7),(0xfce40,3,8),(0xfcf59,3,9),(0xfce3c,3,10),(0xfcf86,3,11),(0x1e5e8e2c,3,12),(0x7037716,3,17),(0x64761f5,3,25),(0x1611294bc,3,36),(0x75cfc2b4,3,37),(0x2778018,3,43),(0x61654b92,3,51),(0x2bd47098,3,54),(0x7e894,4,4),(0xfcf11,4,5),(0xfce94,4,6),(0xfce90,4,7),(0xfcdf3,4,8),(0xfccfa,4,9),(0xfd04b,4,10),(0xfce90,4,11),(0xfcd75,4,12),(0x7e73c,5,5),(0xfceb3,5,6),(0xfcf7e,5,7),(0xfcf4e,5,8),(0xfcfdc,5,9),(0xfcf5e,5,10),(0xfcd26,5,11),(0xfce4a,5,12),(0x7e72d,6,6),(0xfcf86,6,7),(0xfcf8d,6,8),(0xfcf52,6,9),(0xfced7,6,10),(0xfcdb4,6,11),(0xfcea9,6,12),(0x52469e2c,6,29),(0x7e6cb,7,7),(0xfcab3,7,8),(0xfcc13,7,9),(0xfcc9f,7,10),(0xfd561,7,11),(0xfd030,7,12),(0x5bd457fc,7,46),(0x7e66a,8,8),(0xfcbbb,8,9),(0xfcd28,8,10),(0xfd34d,8,11),(0xfd14a,8,12),(0x7e597,9,9),(0xfcbb5,9,10),(0xfd65e,9,11),(0xfd170,9,12),(0x7e7ab,10,10),(0xfd057,10,11),(0xfcf20,10,12),(0x7e31f,11,11),(0xfcbde,11,12),(0x7e74b,12,12),(0x54b238,13,51),(0xe3089a5,14,44),(0x7b57e7d,14,55),(0x46c1b17,15,46),(0x10589cf,17,29),(0x993a5b4,17,44),(0x12a30d2c,17,46),(0x31a9cec,18,44),(0x79e52d,20,56),(0x228af9e,24,35),(0x11f4091,24,44),(0x2e45fcb,25,29),(0xb170349,25,46),(0xc5a8ca1,25,55),(0xd0f18d0,26,46),(0x1249ba5,28,46),(0x1261567f,29,36),(0x75d982,29,43),(0x3e1a9cd,29,50),(0x139165f,29,51),(0x1cfc3fed,29,54),(0xdf69a5b,29,56),(0x3a0a3d,32,43),(0x47ce1f1,32,46),(0xe0aa8ef,32,51),(0x5bd2192,32,54),(0xd09dae62,35,36),(0x39fa59d,35,38),(0x31101ac,35,43),(0x18440cc7,35,46),(0xe38a176,35,51),(0x61d9fd0,36,43),(0x119d604f,36,51),(0x8d6ba16d,36,54),(0x40297f,38,46),(0x1c649a3,43,46),(0x5d2e794,43,52),(0xf97e675,44,50),(0x15b450ad,44,51),(0x5f173a,44,52),(0x5c9c4f4d,44,53),(0x399111cb,44,55),(0x12361465,44,56),(0x1c4888d5,45,46),(0x12977707,45,52),(0xad89645,46,54),(0xe0bef3a,46,56),(0xa602f9e,47,56),(0x5ad82621,49,53),(0x18bb7e6f,49,56),(0x29eec26,50,52),(0x5139574,52,55),(0x23e8c852,53,56),(0xf005b28,55,55),(0x2b109c31,56,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0xbc8de7,![0,1,4,0,-4,0,1,-3,1,3,-1,1,2]),(27715,![14,3,-1,-1,-1,11,-1,-22,-16,-40,-8,38,11]),(0x105c297,![1,4,-2,1,-1,-1,0,2,-1,2,-2,2,0]),(71394,![5,40,-25,12,-10,-5,3,24,-14,23,-20,23,1]),(0x12c7a9,![1,-9,-21,0,0,-1,-9,21,27,14,13,-40,-13]),(0x97592,![14,22,5,-2,-40,-4,4,-15,28,23,-20,-3,23])]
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
theorem conclusion : AffineWireTree.Solves t418 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N418

namespace W113Vega13.C08.N422
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t422
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t422.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x26d428d0a3bb2c8,0x1000210101100,[.raw 2 0x1ff775f 26 0x13702012901261421401d0a1c0a1b0a1a0a140a130a0d01d215]⟩,⟨2,0x7e7450aa78f42c,0x100101111200,[.raw 2 0x37dd57f 10 0x134020b04012c020904]⟩,⟨2,0x1117916b73d26d0,0x110010000211,[.raw 2 0x35f7ff5 25 0x12d0205370f340a2e052c041d021804140611020e020d1915]⟩,⟨2,0x9135f34a7ea54,0x110011000211,[.raw 2 0x35f5ff5 8 0x12d020604013102]⟩,⟨2,0x5cf12de8937be0,0x110010000112,[.raw 2 0x35f7fd7 19 0x12d020534052e052c021d0217021404120f0f]⟩,⟨2,0x86805f1bb88162,0x1010010001112,[.raw 2 0x1df7f57 21 0x136012e012c060a3705330a23061d02190211050d]⟩,⟨2,0x33ad9b50100b48,0x111021010011,[.raw 2 0x357ddf5 17 0x53505330220021d0419020d0a0d013702]⟩,⟨2,0x42e91e932cb768,0x111201010011,[.raw 2 0x357ddf5 26 0x12901261421401d0a1c0a1b0a1a0a140a130a0d01d215013702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t422.length) := [(0x348272e70e62c4,1,16),(0x3d1b9b9a848bd90,1,17),(0x20f7b05c0e608dc,1,32),(0x1383eb0659d58f4,1,33),(0x708fc7a0ad6d2a2,1,49),(0x83487bd9047462,3,43),(0x4a3190b4dcb53b8,12,17),(0xd0f0efae920d46,13,46),(0x153a7c2fdf47fb0,13,51),(0x103d4f726567c0e,13,52),(0x1efa7157927c,14,43),(0x369beacd60e908,14,44),(0x3003e0bf4e5e34,16,44),(0x1251dce97f5f1be,16,45),(0x770bd0c30b4c46,16,54),(0x2266a4ca7aa9f2,17,52),(0x8b9c321a84de14,18,35),(0x9b5d4b17ff1eb8,18,44),(0xefa984038752f0,18,54),(0x72952285380834,20,25),(0x3df2ab607e90550,20,35),(0x9b5d4b17ff1eb8,20,47),(0xeb030dd15980bc,20,51),(0x1f1025c4879790a,20,53),(0x356f86c57cad5c6,21,54),(0x2ce0f0af7d1768,22,29),(0x7f77415279c7ac,22,35),(0x75395d4f60b3b8,22,46),(0x117b3ed1bb1db2,22,54),(0x1c567286d93c7f4,23,35),(0x13c02afcd4d353e,23,54),(0xa4927a213a32c,24,25),(0xd33dd5efdf81b0,25,25),(0x230cacae985fa28,25,44),(0xe3b27fd0178ec8,25,47),(0x24aa9427243102,25,51),(0x12eac447bd2f21c,25,52),(0x234aca6246b852,25,53),(0x17cb14af17f3012,25,55),(0x9be5943f59b1fe,26,44),(0x56c3a1b86e9d8e,26,54),(0xc34550f1ad6a92,27,46),(0x4f30e4132b9c98,27,52),(0x104af4016d60564,28,35),(0x183648e152f0382,28,46),(0x949958ecc4ea160,29,29),(0x9754811758004b0,29,35),(0xac0859631f87a7e,29,45),(0x673e184d0877a3e,29,46),(0x4c5bdcd581d3a46,29,52),(0xebc2be8a9f921c0,29,55),(0x4ae16c4d8a9054,30,52),(0x14b9c5a38d243fa,31,44),(0x117d3bdd493017e,31,46),(0x3ccc3f55461e26,31,52),(0x4ff8922aedd78a,32,45),(0x7efd5234e587134,33,35),(0xac45dbb25fb858,33,46),(0x47650fa8fa6455a,33,54),(0x2649a6b6a0f058,35,40),(0x4e798f64806fa2,35,41),(0xc0f4753f934100,35,42),(0xcdf69fd7d94412,35,43),(0xb90dfdccae325c4,36,55),(0x6ff0d07266bfa8,38,52),(0x98f5b610f9847,40,44),(0x279b97e014a817,40,54),(0x48762fa9aea3bb,40,55),(0x5c86f8cd458e53,41,46),(0x2ee4f5d9429917,42,44),(0x2938be7412b303,42,54),(0xaa1ddc85390d9,43,44),(0xde57ef34f8ed5,43,45),(0x4d721b5aee360,43,49),(0x26975696d0e2c4,43,51),(0x17b6da83784506,43,52),(0x1f765b1cf0c5f,43,53),(0x14eb37b6bb466f,43,54),(0x3d42c2a36d6db7,43,55),(0x28002525ac9ec13,44,51),(0x6242f4a17e714bc,44,55),(0x12f0720d73534da,47,53),(0x3cacfe64a89e6ac,47,55),(0x70680298e17a76,48,52)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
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
theorem conclusion : AffineWireTree.Solves t422 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N422

namespace W113Vega13.C08.N423
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t423
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t423.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,87599,0x20110101100,[.raw 2 0x3fd775f 8 0x12f020137020c04]⟩,⟨2,0x34a2c,0x1020110101100,[.raw 2 0x1fd775f 8 0x12f020c04013702]⟩,⟨2,12739,0x110110002110,[.raw 2 0x35d7fd7 6 0x13602012e02]⟩,⟨2,0x315a8,0x110010000211,[.raw 2 0x35f7ff5 21 0x12d020534052e052c021d0218021404110a060f11]⟩,⟨2,24736,0x111010000211,[.raw 2 0x3577ff5 10 0x12d0209040134020c04]⟩,⟨2,40671,0x121001010011,[.raw 2 0x377ddf5 8 0x13702012f020c04]⟩,⟨2,0x24928,0x1121001010011,[.raw 2 0x177ddf5 8 0x137020c04012f02]⟩,⟨2,0x3107b,0x110010000112,[.raw 2 0x35f7fd7 19 0x12d020534052e052c021d0217021404120f0f]⟩,⟨2,65879,0x100101111200,[.raw 2 0x37dd57f 10 0x134020b04012c020904]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t423.length) := [(1736,0,0),(3458,0,1),(3405,0,2),(3324,0,3),(3478,0,4),(3321,0,5),(3422,0,6),(3299,0,7),(3453,0,8),(3380,0,9),(3435,0,10),(3486,0,11),(3391,0,12),(1819,1,1),(3278,1,2),(3448,1,3),(3388,1,4),(3276,1,5),(3445,1,6),(3319,1,7),(3436,1,8),(3685,1,9),(3487,1,10),(3515,1,11),(3696,1,12),(0x46b14,1,13),(0x1e295,1,14),(0xf3821,1,17),(0xbfdc0,1,24),(0x5d75a,1,25),(0xb7061,1,51),(1731,2,2),(3464,2,3),(3422,2,4),(3564,2,5),(3374,2,6),(3413,2,7),(3403,2,8),(3286,2,9),(3350,2,10),(3397,2,11),(3450,2,12),(1734,3,3),(3365,3,4),(3443,3,5),(3409,3,6),(3436,3,7),(3427,3,8),(3453,3,9),(3420,3,10),(3429,3,11),(3433,3,12),(0xabbe1,3,25),(0x217e2a,3,34),(33786,3,43),(1785,4,4),(3430,4,5),(3322,4,6),(3176,4,7),(3499,4,8),(3168,4,9),(3381,4,10),(3590,4,11),(3406,4,12),(1760,5,5),(3340,5,6),(3489,5,7),(3380,5,8),(3209,5,9),(3349,5,10),(3355,5,11),(3301,5,12),(1770,6,6),(3622,6,7),(3371,6,8),(3612,6,9),(3455,6,10),(3194,6,11),(3222,6,12),(0x177e6c,6,52),(1923,7,7),(3355,7,8),(3642,7,9),(3474,7,10),(3083,7,11),(3051,7,12),(1712,8,8),(3426,8,9),(3415,8,10),(3473,8,11),(3518,8,12),(1981,9,9),(3601,9,10),(3230,9,11),(3378,9,12),(0x8c00a,9,44),(1730,10,10),(3371,10,11),(3460,10,12),(1884,11,11),(3851,11,12),(0x4c721,11,29),(0x1600e4,11,44),(0x11868e,11,46),(0xcfb55,11,52),(1981,12,12),(0x1e8f6,12,52),(95892,13,45),(0x7e5f4,13,46),(56501,13,52),(54685,14,44),(0x1a3c1,14,49),(4199,14,52),(0x49b2e,14,55),(0x50b18,16,44),(0x2f18f,17,29),(3365,17,49),(22945,17,52),(29398,18,29),(0x121a66,18,35),(7719,18,44),(0x1a057,18,46),(0x2b1d9,19,54),(70355,20,35),(32844,20,51),(0x335c7,21,54),(0x53802,22,54),(0xb5ab9,24,35),(38468,24,46),(34648,25,25),(0x7410e,25,29),(0xa0f72,25,35),(0x74a3f,25,39),(0xdcf72,25,44),(0x5f9a9,25,46),(0x30f5b,25,51),(0x63130,28,54),(0x4a505,29,29),(5295,29,43),(0xa724c,29,51),(0x56c66,29,54),(46146,29,55),(0x57533,30,54),(0x28fc7,31,35),(17396,31,54),(0x4f585,33,54),(92170,34,36),(0x1c30e,35,42),(0xa51fe,35,44),(0x8a4e6,35,47),(0x1fafbb,35,51),(0x29ff2f,35,52),(0x2665e0,35,54),(0x153050,36,47),(0x5fd4d,37,44),(0xb13a9,37,52),(62991,40,46),(6049,41,46),(11897,42,44),(26065,43,50),(10345,43,51),(0x15c970,44,51),(0x76dc6,44,53),(0x498df,45,55),(0xe924a,46,54),(0x17a706,50,54),(0x560a3,51,55),(0xa2645,52,55),(47821,53,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x25be5,![3,1,-2,0,-4,3,-1,-2,3,-1,1,-1,-1]),(30137,![0,1,1,0,2,0,-2,-4,1,-3,-1,4,4]),(774,![4,5,5,0,18,1,-24,-39,6,-30,-7,38,40]),(1364,![1,32,-14,2,-11,-20,7,-6,5,40,13,9,25])]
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
theorem conclusion : AffineWireTree.Solves t423 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N423

namespace W113Vega13.C08.N426
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t426
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t426.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,78999,0x10110201100,[.raw 2 0x3dd7f5f 10 0x12f020136020b020106]⟩,⟨2,0x1ebb3,0x1000100111200,[.raw 2 0x1fdf57f 21 0x137020535053405330a23021d021b0219040e0f11]⟩,⟨2,58240,0x10110201110,[.raw 2 0x3dd7f57 8 0x127020136020b04]⟩,⟨2,83053,0x1000100121100,[.raw 2 0x1fdf75f 17 0x13702053505330220021d0419020d0a0d]⟩,⟨2,0x2fd68,0x10120101100,[.raw 2 0x3ddf75f 8 0x12f020138020b04]⟩,⟨2,52104,0x1011010000211,[.raw 2 0x1d77ff5 12 0x1360135012c060134020b04]⟩,⟨2,34287,0x1101021010011,[.raw 2 0x177ddf5 8 0x138020b04012f02]⟩,⟨2,66861,0x1010010000211,[.raw 2 0x1df7ff5 12 0x12c02013601350134020b08]⟩,⟨2,72655,0x1101001210001,[.raw 2 0x177ddfd 8 0x136020b04012702]⟩,⟨2,51257,0x111011020011,[.raw 2 0x3575ff5 17 0x53505330220021d0419020d0a0d013702]⟩,⟨2,26994,0x110101001102,[.raw 2 0x35ddf5f 8 0x132020138022204]⟩,⟨2,40333,0x110010000211,[.raw 2 0x35f7ff5 32 0x12d02323819370536373419321931192e01260a1d081516141e11020e019b1b]⟩,⟨2,98092,0x110010000112,[.raw 2 0x35f7fd7 19 0x12d02053705320a2e021d041702140213140f]⟩,⟨2,15307,0x101101111200,[.raw 2 0x375d57f 12 0x13601350134020b08012c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t426.length) := [(1557,0,0),(4618,0,1),(4096,0,2),(4325,0,3),(6170,0,4),(4656,0,5),(4330,0,6),(3249,0,7),(4604,0,8),(4338,0,9),(3260,0,10),(5673,0,11),(4606,0,12),(1951,1,1),(4294,1,2),(4318,1,3),(4194,1,4),(4764,1,5),(3862,1,6),(4653,1,7),(3751,1,8),(3949,1,9),(4049,1,10),(4145,1,11),(0x37fff2,1,12),(0x6375f,1,20),(0x30d7c,1,35),(0xd294f,1,37),(0x8de7c,1,56),(1657,2,2),(4377,2,3),(4922,2,4),(4131,2,5),(3673,2,6),(4561,2,7),(5591,2,8),(4823,2,9),(4793,2,10),(3362,2,11),(3739,2,12),(2176,3,3),(4324,3,4),(4322,3,5),(4304,3,6),(4314,3,7),(4327,3,8),(4304,3,9),(4339,3,10),(4316,3,11),(4321,3,12),(0x23d28,3,13),(47625,3,15),(0x3a1f5,3,26),(0x3767c,3,28),(0x857b7,3,30),(94688,3,38),(22634,3,40),(48372,3,41),(0x18844,3,43),(0x77ca4,3,48),(0x10a3da,3,53),(1117,4,4),(4486,4,5),(4672,4,6),(4995,4,7),(3004,4,8),(3940,4,9),(4594,4,10),(3403,4,11),(4996,4,12),(2368,5,5),(4127,5,6),(4364,5,7),(3193,5,8),(3980,5,9),(3962,5,10),(5592,5,11),(4379,5,12),(1919,6,6),(4696,6,7),(5034,6,8),(4542,6,9),(4672,6,10),(3399,6,11),(3917,6,12),(1576,7,7),(5446,7,8),(4572,7,9),(4118,7,10),(4985,7,11),(3996,7,12),(1743,8,8),(4269,8,9),(5021,8,10),(3399,8,11),(4670,8,12),(2133,9,9),(4506,9,10),(3833,9,11),(4465,9,12),(2249,10,10),(4547,10,11),(3907,10,12),(2374,11,11),(3584,11,12),(0xb1dfb,11,46),(2587,12,12),(23366,12,43),(2250,16,43),(0x1a341,16,44),(0x32951,16,45),(0x8d224,16,51),(0x9a188,16,52),(93086,18,46),(33400,18,54),(0x2c621,19,35),(49287,20,52),(0x3abdd,20,53),(90201,25,44),(36891,29,29),(32675,29,30),(0x152a73,29,36),(507,29,40),(677,29,47),(0x1c7c0,29,48),(0x78973,29,51),(0x31ac8,29,52),(0x3dbc5,29,53),(0x39bae,29,56),(32855,30,51),(0x4126d,30,53),(0x437803,35,36),(0x93fbd,35,53),(0x430d43,35,56),(0x14a638,36,44),(0x1233a7,36,46),(0x3d6b3,36,55),(71074,37,44),(0x20cc6,37,55),(1298,40,44),(0x4c98a,44,47),(0xd6ec0,44,51),(0x1930d0,44,53),(0xbde72,44,56),(0x1a4b5,45,54),(0x8163c,46,51),(0xbffac,46,53),(0xff1f7,46,56),(0x8922b,47,55),(48550,50,52),(0x89fdf,51,54),(0x227e5,52,53),(0x4766f,52,55),(0x719eb,55,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(370,![12,-9,-40,0,12,7,-34,23,14,5,13,-29,-16]),(125,![11,11,-21,0,15,37,-24,-3,-33,-13,-21,40,5]),(231,![3,7,-3,0,21,-4,-1,-8,1,2,-21,-25,40]),(40283,![2,1,3,0,-3,2,0,-4,-1,0,-2,3,1]),(523,![24,1,1,0,-40,4,6,-1,23,5,19,-34,-11]),(85386,![4,2,-2,0,1,-3,-2,0,-2,0,1,-1,4]),(185,![34,-27,-9,0,-6,-11,25,12,-40,-19,7,17,-28]),(276,![3,40,-20,0,11,-27,13,-18,20,18,24,30,-34]),(1602,![6,9,6,0,8,6,8,-17,-31,-13,-24,40,19]),(1013,![8,22,-12,0,-21,40,-22,-3,-1,17,-3,-4,6]),(152,![7,-40,18,0,-12,23,-18,-27,11,-26,4,6,-16]),(11218,![3,-1,1,0,-4,-1,1,3,-4,-1,2,-1,0]),(559,![32,-10,13,0,-40,-9,6,31,-40,-10,15,-9,2])]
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
theorem conclusion : AffineWireTree.Solves t426 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N426

namespace W113Vega13.C08.N427
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t427
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t427.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x6b9b624,0x10110201100,[.raw 2 0x3dd7f5f 10 0x12f020136020b020106]⟩,⟨2,0x7969b85,0x10110201110,[.raw 2 0x3dd7f57 8 0x127020136020b04]⟩,⟨2,0x7a9e4d3,0x1000100111200,[.raw 2 0x1fdf57f 21 0x137020535053405330a23021d021b0219040e0f11]⟩,⟨2,0xc41259f,0x1000100121100,[.raw 2 0x1fdf75f 17 0x13702053505330220021d0419020d0a0d]⟩,⟨2,0x2bfc9fa,0x111011020011,[.raw 2 0x3575ff5 17 0x53505330220021d0419020d0a0d013702]⟩,⟨2,0x28890ca,0x110100201100,[.raw 2 0x35dff5f 23 0x1380201290521051e0a1a2019051705150511050d6913]⟩,⟨2,0xc09143,0x110100201110,[.raw 2 0x35dff57 33 0x13802010402933601e133052b032a0c2632256424141b01e6191418321705ee17]⟩,⟨2,0x165cd98,0x1010010000211,[.raw 2 0x1df7ff5 19 0x12c020538053505340533021d041904110a0f]⟩,⟨2,0x4b61bd,0x110011000211,[.raw 2 0x35f5ff5 10 0x1360130012d06013102]⟩,⟨2,0x2130a81,0x1101001210001,[.raw 2 0x177ddfd 8 0x136020b04012702]⟩,⟨2,0x2fe83a7,0x1101001210011,[.raw 2 0x177ddf5 10 0x136020b020106012f02]⟩,⟨2,0x18901f,0x110010000211,[.raw 2 0x35f7ff5 25 0x12d020537053605340530052e021d021802140211020e0f15]⟩,⟨2,0xb9171ae,0x110010000112,[.raw 2 0x35f7fd7 19 0x12d02053705320a2e021d041702140213140f]⟩,⟨2,0x9ee7f5,0x110010001112,[.raw 2 0x35f7f57 21 0x1330201040a360a24011d011b0118011401120a0f]⟩,⟨2,0x4ada9f,0x101101111200,[.raw 2 0x375d57f 19 0x538053505340533021d041904110a0f012c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t427.length) := [(0xd644e,0,0),(0x1ac8a4,0,1),(0x1aca0f,0,2),(0x1ac9d4,0,3),(0x1ac8a9,0,4),(0x1ac7c0,0,5),(0x1ac5a5,0,6),(0x1acd20,0,7),(0x1aca78,0,8),(0x1ac875,0,9),(0x1acf11,0,10),(0x1aca8e,0,11),(0x1ac934,0,12),(0xd6389,1,1),(0x1acd42,1,2),(0x1aca05,1,3),(0x1ac84d,1,4),(0x1ac8a9,1,5),(0x1ac537,1,6),(0x1acd07,1,7),(0x1aca2c,1,8),(0x1ac6bf,1,9),(0x1acccd,1,10),(0x1ac786,1,11),(0x1acbf9,1,12),(0xb5a5e28,1,25),(0xb3909c6,1,37),(0x1acbac25,1,48),(0x7e6ee652,1,51),(0x650b8e1a,1,53),(0xd6146,2,2),(0x1ac9ca,2,3),(0x1acb88,2,4),(0x1ac92f,2,5),(0x1acdc0,2,6),(0x1accdb,2,7),(0x1ac903,2,8),(0x1ad013,2,9),(0x1acbc9,2,10),(0x1acc6c,2,11),(0x1ac589,2,12),(0xd64f8,3,3),(0x1ac9ee,3,4),(0x1aca01,3,5),(0x1aca0d,3,6),(0x1aca06,3,7),(0x1aca02,3,8),(0x1aca12,3,9),(0x1ac9fe,3,10),(0x1ac9f8,3,11),(0x1aca02,3,12),(0x253aadd7,3,13),(0x188c990c,3,15),(0x116e8237,3,21),(0x1d3741de,3,33),(0x4b56d04,3,38),(0x882d4dd,3,40),(0x17099e,3,41),(0x222b237,3,43),(0xd66ab,4,4),(0x1acd0f,4,5),(0x1accac,4,6),(0x1ac69d,4,7),(0x1accb1,4,8),(0x1ac8dc,4,9),(0x1ac3d8,4,10),(0x1ac621,4,11),(0x1aca9d,4,12),(0xd659a,5,5),(0x1ac9e7,5,6),(0x1ac9ae,5,7),(0x1acbb0,5,8),(0x1aca38,5,9),(0x1ac7a8,5,10),(0x1ac8bf,5,11),(0x1aca65,5,12),(0xd61c8,6,6),(0x1acbb9,6,7),(0x1acae5,6,8),(0x1ac648,6,9),(0x1ac924,6,10),(0x1ac811,6,11),(0x1aced9,6,12),(0xbaa669f,6,53),(0xd61a1,7,7),(0x1ac7c4,7,8),(0x1ac982,7,9),(0x1ac8ac,7,10),(0x1ad09f,7,11),(0x1acb34,7,12),(0xd649b,8,8),(0x1acaad,8,9),(0x1ac5dd,8,10),(0x1ac9a8,8,11),(0x1acc43,8,12),(0xd62aa,9,9),(0x1ac8e2,9,10),(0x1ac785,9,11),(0x1acdce,9,12),(0x599237a,9,25),(0x28082a6c,9,36),(0xd66ee,10,10),(0x1acd85,10,11),(0x1acaae,10,12),(0xd6193,11,11),(0x1ac95d,11,12),(0xd622f,12,12),(0x5fb2c059,12,35),(0x141f363,12,43),(0x418ef65a,12,52),(0x7af9a51,14,56),(0x5b6d387,16,29),(0x13aef7da,16,35),(0x154cdc1e,16,44),(0x12709ac8,16,52),(0xed47e6,18,46),(0x298b2b3,18,54),(0x5fdb79a,20,29),(0x23aa0528,20,35),(0x718d78,20,43),(0x4dc828f,20,44),(0x2900681,20,47),(0x1247786,20,51),(0x5b9cc6d,20,52),(0x15f86790,20,53),(0x1760a3c,24,46),(0x1fbe77e8,24,56),(0x1b5d014f,25,46),(0xe34c35e,25,54),(0x584d30af,29,36),(0x4be0585,29,47),(0x17d6e5c,29,53),(0x51d7684,30,53),(0x168b722a8,35,36),(0x2d2e638,36,43),(0x60f6d353,36,46),(0x137aa66a,36,52),(0x3ecb4eb0,36,53),(0x3533bea,37,44),(0x788a14,38,44),(0xc9c16e,38,56),(0x133d576c,44,47),(0x3b6d03aa,44,48),(0x2d7b96e5,44,53),(0xf555e7,44,56),(0x473a69cc,46,53),(0x2d7bd725,48,56),(0xbad09ad,50,56),(0x39a831e4,51,54),(0xd127f84,51,56),(0x1007dfae,52,53),(0xc5bd3d7,52,55),(0x17d7e1f1,52,56),(0x175209eb,53,56),(0x10ee40b,55,55),(0xb8a180a,55,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0xb2c9f,![15,6,28,0,-23,10,21,-23,-13,1,-40,33,12]),(0xa7f85,![8,32,-39,0,9,5,40,-8,-4,39,-8,20,-25]),(0x15cad1,![12,7,13,0,1,3,-8,-40,-14,-6,-20,39,26]),(0x198d16,![20,7,7,0,-36,-20,-18,13,-18,-9,40,16,-2]),(0x4f924,![40,-10,-26,0,13,3,-7,18,-38,4,-14,-25,29]),(0x16b8aa,![2,-40,7,0,6,-1,-16,-4,7,-25,3,-2,-2]),(0x2e6d7,![32,13,34,0,-35,13,40,-31,-5,-12,-29,-12,-3]),(0x266fbd7,![1,-2,-1,0,-2,1,0,0,2,3,2,-4,0]),(0x42597,![34,-15,-24,0,29,17,-33,-40,2,-16,-24,0,29]),(0x853ec9,![1,-1,-2,0,0,-1,2,-3,2,1,1,4,-4]),(0x25465c,![9,-13,-22,0,3,-8,20,-30,18,7,13,38,-40])]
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
theorem conclusion : AffineWireTree.Solves t427 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N427

namespace W113Vega13.C08.N430
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t430
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t430.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x845eaff,0x112011000011,[.raw 2 0x35f5ff5 6 0x13702013102]⟩,⟨2,0x140b9f9a,0x10120101100,[.raw 2 0x3ddf75f 8 0x12f020139020b04]⟩,⟨2,0x3d9d80,0x10110201100,[.raw 2 0x3dd7f5f 10 0x12f020136020b020106]⟩,⟨2,0xffdb23,0x110011000211,[.raw 2 0x35f5ff5 8 0x12d020604013102]⟩,⟨2,0x33575bd,0x1011010000211,[.raw 2 0x1d77ff5 10 0x12c0209040134020b04]⟩,⟨2,0x4f22f06,0x10110201110,[.raw 2 0x3dd7f57 8 0x127020136020b04]⟩,⟨2,0xe20497,0x1002100111100,[.raw 2 0x1fdf55f 6 0x13102013702]⟩,⟨2,0x39f5efd,0x1101021010011,[.raw 2 0x177ddf5 8 0x139020b04012f02]⟩,⟨2,0x4f19ef6,0x101101011002,[.raw 2 0x375dd7f 24 0x13802643601c82c092b042a642701c82332155a1003a911]⟩,⟨2,0x50c0ac0,0x110010000211,[.raw 2 0x35f7ff5 30 0x12d0232392d36373419321931052e052c01260821021d1e142011019b19]⟩,⟨2,0x6c133ed,0x1010010000112,[.raw 2 0x1df7fd7 38 0x12c020f853801fa34092b132a03f4230baa2202981e02981c5a1a01be1901be125a1114c119]⟩,⟨2,0xa3e0ca,0x110101001102,[.raw 2 0x35ddf5f 8 0x132020139022204]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t430.length) := [(0x752c4,0,0),(0xea50a,0,1),(0xea4be,0,2),(0xea546,0,3),(0xea6b9,0,4),(0xea502,0,5),(0xea375,0,6),(0xea4cd,0,7),(0xea58d,0,8),(0xea3ca,0,9),(0xea500,0,10),(0xea621,0,11),(0xea4b7,0,12),(0x7528a,1,1),(0xea51b,1,2),(0xea50e,1,3),(0xea519,1,4),(0xea536,1,5),(0xea56e,1,6),(0xea505,1,7),(0xea51b,1,8),(0xea4fb,1,9),(0xea510,1,10),(0x4ddd2096,1,11),(0x519c0612,1,12),(0xa319f28,1,13),(0x1e5e1db,1,14),(0x27c93a96,1,16),(0x2d20167f,1,17),(0x890a52a,1,18),(0x1fe99b92,1,35),(0xc744f8,1,38),(0x34285fee,1,54),(0x752dd,2,2),(0xea516,2,3),(0xea495,2,4),(0xea4f8,2,5),(0xea791,2,6),(0xea51d,2,7),(0xea405,2,8),(0xea5b2,2,9),(0xea4c8,2,10),(0xea537,2,11),(0xea62f,2,12),(0x7529f,3,3),(0xea553,3,4),(0xea522,3,5),(0xea50d,3,6),(0xea50f,3,7),(0xea526,3,8),(0xea51d,3,9),(0xea4ec,3,10),(0xea509,3,11),(0xea51b,3,12),(0x29e8810,3,13),(0x1120f514,3,15),(0xc52c4aed,3,36),(0x5955867,3,40),(0x3194d6a,3,43),(0x72dd8f7f,3,45),(0x29736a0,3,47),(0x46c6a6d7,3,48),(0xac289e81,3,53),(0x72d19605,3,57),(0x75585,4,4),(0xea305,4,5),(0xea35c,4,6),(0xea490,4,7),(0xea2ea,4,8),(0xea0f5,4,9),(0xea3e5,4,10),(0xea8e8,4,11),(0xea55e,4,12),(0x752e0,5,5),(0xea3d1,5,6),(0xea583,5,7),(0xea794,5,8),(0xea6c9,5,9),(0xea5d6,5,10),(0xea309,5,11),(0xea42f,5,12),(0x756f5,6,6),(0xea54e,6,7),(0xea0d8,6,8),(0xea713,6,9),(0xea461,6,10),(0xea5ce,6,11),(0xea8a4,6,12),(0x752bc,7,7),(0xea504,7,8),(0xea5d3,7,9),(0xea55f,7,10),(0xea474,7,11),(0xea4e2,7,12),(0x75441,8,8),(0xea602,8,9),(0xea62f,8,10),(0xea322,8,11),(0xea312,8,12),(0x7545f,9,9),(0xea63e,9,10),(0xea1e3,9,11),(0xea4a1,9,12),(0x752d5,10,10),(0xea3e1,10,11),(0xea477,10,12),(0x75449,11,11),(0xea68a,11,12),(0x753a6,12,12),(0x61d8f1da,12,45),(0x83c44d4,12,52),(0x5d8bf48d,12,56),(0x112329db,13,44),(0x5d58faa,13,51),(0x19f544b,15,44),(0xb088a3e,16,44),(0x188b5aa4,16,52),(0x10cae30,17,52),(0x15f0ca5,20,20),(0x2814975f,20,52),(0xa819287,20,53),(0x83bd8f4,20,55),(0x4580291,23,44),(0x6df102b,24,44),(0x16228bed,27,44),(0xaa3e4dd,29,29),(0x28f73614,29,36),(0x3369b144,29,48),(0x1f558f45,29,51),(0x2954035,29,52),(0x4e059c4,29,55),(0x1a4c10f,29,56),(0x211488f0,29,57),(0x137fd966,32,45),(0x4d84b6a,32,52),(0xc738a5,32,56),(0x3c358973,35,36),(0x12f8d8ee5,35,45),(0x453b1429,35,48),(0x4aaf7ec9,35,53),(0xa9808cd9,35,56),(0x1df7f27dc,35,57),(0x3dc7112f,36,44),(0x699c2f8e,36,51),(0x53fffb8f,36,52),(0x4a801cd,37,52),(0x1306c0,41,44),(0x3bd7a,43,56),(0xc225c5,43,57),(0x2fc0dd23,44,44),(0xc42fdd8,44,45),(0xce1d392,44,47),(0x70f4c36f,44,53),(0x44ca6d6d,44,57),(0x2cced27,46,57),(0x30b36fd,48,49),(0x1e497766,49,52),(0x3914360,49,55),(0x356b30ea,49,57),(0xfcd24fd,50,52),(0xd9b6d93,52,54),(0x88a5cd6,53,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x13a56f1,![4,0,-3,0,-3,3,-3,-2,3,-2,-1,0,0]),(0x31740,![3,7,9,0,-4,5,20,-21,-10,-31,-11,40,34]),(0x1ce6c5,![3,0,-10,0,-20,20,-40,-1,34,7,10,-17,-18]),(115,![14,0,-10,0,40,-10,-34,-4,-1,-31,-6,21,-7]),(0x2b23df,![0,0,1,0,-16,40,-4,-15,-21,-17,2,19,11]),(0x3c2daf4,![1,-2,-1,4,-1,-1,-1,1,-1,1,1,1,1])]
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
theorem conclusion : AffineWireTree.Solves t430 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N430

namespace W113Vega13.C08.N431
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t431
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t431.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x8a0de88,0x112011000011,[.raw 2 0x35f5ff5 6 0x13702013102]⟩,⟨2,0x42e741a,0x111012000011,[.raw 2 0x3577ff5 8 0x137020134020c04]⟩,⟨2,0x9df3c4a,0x110100201100,[.raw 2 0x35dff5f 26 0x13902012901260a210a1e141a40190a170a150a130a0d01d215]⟩,⟨2,0x551ba61,0x10110201100,[.raw 2 0x3dd7f5f 10 0x12f020136020b020106]⟩,⟨2,0x91ebab6,0x10110201110,[.raw 2 0x3dd7f57 8 0x127020136020b04]⟩,⟨2,0x6273b34,0x1002100111100,[.raw 2 0x1fdf55f 6 0x13102013702]⟩,⟨2,0x3bdf9d1,0x110011000211,[.raw 2 0x35f5ff5 8 0x12d020604013102]⟩,⟨2,0x62c96c,0x1010010100112,[.raw 2 0x1df77d7 17 0x1439142c012b08190a150a102d0d013802]⟩,⟨2,0x447db4c,0x110010000211,[.raw 2 0x35f7ff5 21 0x12d020534052e052c021d0218021404110a060f11]⟩,⟨2,0x273acc2,0x110010000112,[.raw 2 0x35f7fd7 19 0x12d020534052e052c021d0217021404120f0f]⟩,⟨2,0xc9ff98,0x110010001112,[.raw 2 0x35f7f57 25 0x13302010405383c361431012a3c240a1d0218081702145013]⟩,⟨2,0x753a93,0x1010010001112,[.raw 2 0x1df7f57 27 0x12c0203040a390a38053605340a2d0525021d0419021802130f15]⟩,⟨2,0x4390553,0x101101011002,[.raw 2 0x375dd7f 17 0x138021439142c012b08190a150a102d0d]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t431.length) := [(0x10b48c,0,0),(0x21660e,0,1),(0x2165c0,0,2),(0x216596,0,3),(0x2161a7,0,4),(0x21663f,0,5),(0x216731,0,6),(0x216106,0,7),(0x21662a,0,8),(0x216237,0,9),(0x216476,0,10),(0x216af7,0,11),(0x2168cf,0,12),(0x10b2f9,1,1),(0x2165a5,1,2),(0x21659a,1,3),(0x2165d3,1,4),(0x216589,1,5),(0x216604,1,6),(0x2165b2,1,7),(0x216578,1,8),(0x21654c,1,9),(0x2165a0,1,10),(0x216626,1,11),(0x216614,1,12),(0x2b6e349,1,14),(0x1bae0fb7,1,17),(0x18f262e0a,1,35),(0x4460aa2d,1,45),(0x721b955d,1,49),(0x33d54eaf,1,51),(0x4494f060,1,53),(0x10b2e9,2,2),(0x2165e0,2,3),(0x2164a1,2,4),(0x2166eb,2,5),(0x2164f3,2,6),(0x216542,2,7),(0x216600,2,8),(0x2165f1,2,9),(0x2164f4,2,10),(0x216631,2,11),(0x2166df,2,12),(0x10b308,3,3),(0x2165db,3,4),(0x2165d4,3,5),(0x2165b9,3,6),(0x216594,3,7),(0x2165f5,3,8),(0x21659f,3,9),(0x21658c,3,10),(0x2165c1,3,11),(0x21659f,3,12),(0x3995ae2f,3,13),(0x31b035b3,3,15),(0x5dc4426,3,23),(0x360a725d,3,24),(0xd72859d,3,25),(0xbac15459,3,36),(0x12285a,3,38),(0x1987bb9,3,40),(0x48e7b324,3,47),(0xfafc5a2f,3,48),(0x10b510,4,4),(0x216318,4,5),(0x21609c,4,6),(0x216a95,4,7),(0x21679d,4,8),(0x216a80,4,9),(0x216a59,4,10),(0x21636e,4,11),(0x2161ae,4,12),(0x10b38f,5,5),(0x216aa0,5,6),(0x216515,5,7),(0x2162c1,5,8),(0x216342,5,9),(0x216435,5,10),(0x216804,5,11),(0x2166a4,5,12),(0x10b120,6,6),(0x216239,6,7),(0x21674d,6,8),(0x2164a2,6,9),(0x21634b,6,10),(0x216904,6,11),(0x216aca,6,12),(0x10fc02e8,6,57),(0x10b648,7,7),(0x2165c6,7,8),(0x216b9d,7,9),(0x2168c4,7,10),(0x215f03,7,11),(0x216153,7,12),(0x10b2dc,8,8),(0x21655d,8,9),(0x21670a,8,10),(0x216625,8,11),(0x2163ab,8,12),(0x10b5b5,9,9),(0x21697d,9,10),(0x215f30,9,11),(0x215fd4,9,12),(0x10b405,10,10),(0x215f75,10,11),(0x2161f7,10,12),(0x10b412,11,11),(0x216c6c,11,12),(0x10b535,12,12),(0x43affe34,12,57),(0x1d1136fe,13,44),(0xe5ff476,13,57),(0xdcf9ba0,15,44),(0x1cacc4dd,16,52),(0x2113849e,17,52),(0x9b61ac3,17,57),(0x31c509f,18,52),(0x40b5f57,20,51),(0x1893fb1a,20,52),(0x293919d,21,44),(0x11a67b44,24,52),(0x3b6d2b5,25,44),(0x2977c14e,25,52),(0x143a8641,26,44),(0x273e3b1,27,44),(0x5be0f114,29,36),(0x48c04eb1,29,48),(0x32f86bf,29,51),(0x33ccbdc8,30,44),(0x3ee88f8,31,44),(0x27bb6611,32,57),(0xfd58913c,35,36),(0xcc99fe4,35,39),(0x7894bd68,35,55),(0x89df8cdd,35,56),(0x1c48d7b,36,43),(0x13c3a8cb,36,46),(0x483d0656,36,57),(0x23b13a3,38,44),(43525,38,57),(0x473c030e,39,44),(0x4daf4e,42,52),(0x13fe37b,43,44),(0x64fec0,43,55),(0x282f03e,43,56),(0x41e39fb,44,48),(0x23c01347,44,51),(0x3193fb2,45,46),(0x2d8353a9,45,54),(0x419f554,46,48),(0x2b47a4d0,46,56),(0x394e1179,48,57),(0x74222c9,49,55),(0x62a5c45,51,52),(0x4e0bacb4,51,57),(0x5385c3a,52,56),(0x67f95b6,52,57),(0x1e83f617,54,55),(0x20cd6b15,56,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x1ada16d,![0,0,3,0,-2,-1,3,-3,-1,-1,-2,4,4]),(0xd8287,![18,0,6,0,33,-14,32,-8,-3,-15,-21,-40,-2]),(0x58541,![7,5,0,0,4,-9,22,-12,-10,-40,-14,38,20]),(0x1e526,![12,15,12,0,-3,21,-32,-14,8,7,-40,0,16]),(99603,![29,0,4,0,-40,14,31,-39,-9,-37,-19,39,24]),(0xaff7a2,![2,0,-2,0,2,-1,0,0,-1,-3,2,2,-4]),(0xbf8be,![5,0,4,0,3,-40,3,-21,33,6,13,4,8]),(0x146850,![4,0,6,0,-4,-17,40,-2,-21,-25,5,31,-9]),(0x13dce5,![17,0,10,0,-9,-4,-4,-30,14,-7,-31,17,40]),(0x28765,![23,0,-8,0,25,-40,-9,-22,27,-4,20,-3,-18])]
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
theorem conclusion : AffineWireTree.Solves t431 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N431

namespace W113Vega13.C08.N432
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t432
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t432.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,30578,0x111012000011,[.raw 2 0x3577ff5 8 0x137020134020c04]⟩,⟨2,0x24dfd,0x112011000011,[.raw 2 0x35f5ff5 6 0x13702013102]⟩,⟨2,0x32a27,0x10110201100,[.raw 2 0x3dd7f5f 10 0x12f020136020b020106]⟩,⟨2,0x1acf3,0x10110201110,[.raw 2 0x3dd7f57 8 0x127020136020b04]⟩,⟨2,65892,0x1010010000211,[.raw 2 0x1df7ff5 35 0x12c0201b9375f3501b934042b0a2301b422041e021d021c021b021a0218761102a71b]⟩,⟨2,0x213d8,0x1002100111100,[.raw 2 0x1fdf55f 6 0x13102013702]⟩,⟨2,26006,0x1020010101110,[.raw 2 0x1ff7757 23 0x138020304193619331932012b01261925281d0a186411]⟩,⟨2,90312,0x121101010001,[.raw 2 0x375ddfd 23 0x193619331932012b01261925281d0a1864110138020304]⟩,⟨2,0x2ca1c,0x110010000211,[.raw 2 0x35f7ff5 23 0x12d02053605340530052e052c021d0218021404110f13]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t432.length) := [(6225,0,0),(11724,0,1),(10560,0,2),(11443,0,3),(12321,0,4),(11101,0,5),(10899,0,6),(11435,0,7),(11283,0,8),(10984,0,9),(11752,0,10),(11166,0,11),(12032,0,12),(0x50a469,1,1),(10526,1,2),(11543,1,3),(10767,1,4),(10773,1,5),(12331,1,6),(11639,1,7),(11029,1,8),(11470,1,9),(12964,1,10),(0x368c4a,1,11),(0x3923f6,1,12),(0x70dc7,1,49),(0x941b4,1,54),(6192,2,2),(11500,2,3),(11941,2,4),(11733,2,5),(11289,2,6),(11675,2,7),(12091,2,8),(11838,2,9),(10874,2,10),(10340,2,11),(11162,2,12),(5751,3,3),(11427,3,4),(11483,3,5),(11508,3,6),(11513,3,7),(11499,3,8),(11506,3,9),(11490,3,10),(11508,3,11),(11478,3,12),(0x25e34,3,13),(0xf1783,3,15),(0x300f6,3,23),(0xe6328,3,24),(0x9cc27,3,27),(0xf6375,3,31),(16560,3,38),(75072,3,40),(0x284605,3,44),(0x2641ef,3,47),(0x11388d,3,51),(0x3d855,3,53),(6162,4,4),(12288,4,5),(10162,4,6),(10954,4,7),(11876,4,8),(11029,4,9),(9887,4,10),(10669,4,11),(12315,4,12),(5781,5,5),(10634,5,6),(11298,5,7),(12438,5,8),(11059,5,9),(11177,5,10),(10813,5,11),(11885,5,12),(6478,6,6),(11928,6,7),(11076,6,8),(12179,6,9),(13065,6,10),(12329,6,11),(10719,6,12),(5660,7,7),(11320,7,8),(11705,7,9),(11811,7,10),(11987,7,11),(11583,7,12),(5840,8,8),(11065,8,9),(10111,8,10),(11477,8,11),(11703,8,12),(6194,9,9),(12166,9,10),(11556,9,11),(11218,9,12),(6319,10,10),(13400,10,11),(10732,10,12),(6126,11,11),(10494,11,12),(0x4e32a,11,44),(0x9db47,11,45),(5763,12,12),(0x1453ad,12,45),(0x130101,12,52),(724,13,55),(0x1a8e7,16,44),(0x4b1c6,16,51),(0x42279,16,52),(4407,16,56),(0x2c4b0,17,44),(0x38ddc,17,52),(66183,20,56),(19416,23,56),(92326,24,29),(0x3aeaa,24,44),(24058,24,46),(0x6e824,24,56),(0x4192a,25,35),(5147,25,43),(0x426c8,25,46),(34600,27,56),(0x2589b0,29,36),(0x2ce5b,29,47),(0xb22d9,29,48),(0x4d359,29,51),(0x4b9fa,29,53),(0xab6c4,29,55),(0x51d6d,31,56),(0x2729e,32,52),(17381,34,43),(172,36,43),(0xf2071,36,46),(0xe132f,36,49),(0x36c2dd,36,51),(0x20b305,36,52),(0x4edd18,36,56),(2579,39,43),(1566,43,43),(35704,43,44),(8974,43,46),(34156,43,47),(78916,43,55),(0x442ae,44,49),(0x69c1c,44,53),(0x11e11a,44,56),(0x79c5b,45,46),(0x185948,46,48),(0x18fa2,47,53),(0x1695f4,47,56),(0x14991a,48,56),(0x842c9,49,52),(0x73fa4,50,51),(0x1d1063,51,55),(0x9c5fe,51,56),(0x130700,52,53),(78707,53,56),(0x32018c,55,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(549,![19,9,16,0,-27,19,5,-26,-3,-20,-27,40,24]),(343,![10,-20,16,0,25,10,-16,-3,0,-3,-40,-34,18]),(122,![7,-3,-7,0,-9,8,-10,18,2,35,6,-40,-37]),(551,![4,12,16,0,-5,13,-4,14,-18,15,-40,14,-1]),(274,![40,8,-33,0,24,7,-29,-1,-13,-10,-6,-9,13]),(328,![20,34,-25,0,-21,-22,39,11,-40,12,29,21,-9]),(1196,![10,10,-3,0,-3,7,0,-19,8,-40,-14,33,25]),(90,![23,13,-14,0,7,14,14,9,-40,4,-19,2,-8])]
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
theorem conclusion : AffineWireTree.Solves t432 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N432

namespace W113Vega13.C08.N435
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t435
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t435.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x1f5fd,0x111012000011,[.raw 2 0x3577ff5 10 0x1360201350131013006]⟩,⟨2,74793,0x112011000011,[.raw 2 0x35f5ff5 6 0x13602013102]⟩,⟨2,0x3d5b3,0x111021000011,[.raw 2 0x357dff5 23 0x1360237353230022b0221021f02192e181610020f7313]⟩,⟨2,65319,0x10110201100,[.raw 2 0x3dd7f5f 12 0x12f020135020b0209020108]⟩,⟨2,21479,0x1000120111100,[.raw 2 0x1fdf55f 23 0x37353230022b0221021f02192e181610020f7313013602]⟩,⟨2,0x210d5,0x1002100111100,[.raw 2 0x1fdf55f 6 0x13102013602]⟩,⟨2,82081,0x1010010000211,[.raw 2 0x1df7ff5 23 0x12c0205370a360a34052d0a220220021806110a091413]⟩,⟨2,23484,0x1010010100102,[.raw 2 0x1df77df 27 0x283514330f2f052d1e2c012a01261e22041d041806163c17013702]⟩,⟨2,7395,0x1101001210011,[.raw 2 0x177ddf5 12 0x135020b0209020108012f02]⟩,⟨2,77323,0x1101001210001,[.raw 2 0x177ddfd 10 0x135020b020906012702]⟩,⟨2,0x20739,0x101101011012,[.raw 2 0x375dd77 27 0x13702283514330f2f052d1e2c012a01261e22041d041806163c17]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t435.length) := [(3194,0,0),(6468,0,1),(6882,0,2),(6292,0,3),(5847,0,4),(6571,0,5),(6571,0,6),(5759,0,7),(6458,0,8),(6211,0,9),(6123,0,10),(6752,0,11),(6462,0,12),(3143,1,1),(6473,1,2),(0x89b16,1,3),(6284,1,4),(6213,1,5),(6403,1,6),(6289,1,7),(6432,1,8),(6511,1,9),(6249,1,10),(6192,1,11),(0xd238e8,1,12),(0x2451b,1,14),(0xded68,1,17),(0xf2b0e,1,20),(0x48139,1,48),(0x22532,1,50),(0x34ccb4,1,54),(0x60fb0,1,55),(3283,2,2),(6280,2,3),(5794,2,4),(6518,2,5),(6252,2,6),(6048,2,7),(6525,2,8),(6663,2,9),(5808,2,10),(6117,2,11),(5967,2,12),(0xb4be0,2,53),(3110,3,3),(6356,3,4),(6452,3,5),(6348,3,6),(6504,3,7),(6220,3,8),(6364,3,9),(6418,3,10),(0x43dded,3,11),(6307,3,12),(0x32f72,3,13),(0x118f12,3,16),(0x86b42,3,24),(0x2b64f,3,36),(0x243e1,3,43),(0x278da2,3,45),(0x186ebd,3,48),(3593,4,4),(6291,4,5),(6186,4,6),(7065,4,7),(6127,4,8),(6052,4,9),(7044,4,10),(6447,4,11),(6546,4,12),(2969,5,5),(6691,5,6),(6375,5,7),(6168,5,8),(6971,5,9),(6157,5,10),(6082,5,11),(6508,5,12),(2961,6,6),(6192,6,7),(6820,6,8),(5984,6,9),(6256,6,10),(6271,6,11),(6001,6,12),(3230,7,7),(6489,7,8),(5403,7,9),(7156,7,10),(6822,7,11),(6683,7,12),(2954,8,8),(7107,8,9),(6094,8,10),(6332,8,11),(6450,8,12),(2413,9,9),(6634,9,10),(7135,9,11),(6392,9,12),(3320,10,10),(6023,10,11),(6335,10,12),(2787,11,11),(6039,11,12),(0xa825d,11,29),(0xebada,11,53),(2998,12,12),(0x28284,12,29),(0x38a17,13,20),(0x1a6ec,13,29),(0x23753,13,34),(0x21e85,13,47),(0x7c0e8,13,51),(0xb8ad7,13,53),(0x32646,14,45),(0x782de,14,53),(21628,16,29),(0x81b68,16,51),(0x32129,16,52),(0x2ef91,17,45),(0x51874,17,53),(24531,19,53),(95296,20,24),(0x268fe,20,44),(0xd397d,20,52),(0x41a89,24,29),(0x53460,24,34),(0xc7900,24,44),(0x2f3eb,25,44),(0x35c0a,26,53),(0x450a1,28,53),(0xe216e,29,36),(0xadbac,29,45),(0x17d423,29,48),(0x202cd,29,51),(0xed837,29,53),(0xba542,29,54),(0x5d6cf,29,55),(51456,30,44),(74482,32,45),(0x7ade0,33,53),(34781,34,43),(0x2ab051,34,44),(0x11a9dc,34,52),(0x447c3d,35,36),(0x56145,35,52),(2571,35,53),(0x3deada,35,54),(42293,35,55),(0x71d60,37,44),(5163,42,44),(34917,43,49),(0x18c9bf,44,45),(0x49967,44,47),(0x5c24a,44,54),(0x243a1,45,51),(0x149236,47,49),(0x1c4711,48,51),(0x9fc99,49,52),(0x1757da,49,55),(0x147b0b,51,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(221,![15,5,36,-3,-40,1,20,-34,0,15,-26,9,5]),(40862,![4,1,-3,1,0,-1,-3,2,-1,4,-4,1,2]),(11096,![0,1,-2,1,-1,-1,2,0,0,-3,0,4,3]),(1307,![15,-25,7,31,11,-40,1,-15,24,1,6,-27,15]),(1161,![4,-3,-40,2,27,10,-39,29,16,-16,11,-25,-27]),(3936,![9,-3,-4,-1,1,-13,9,20,-16,40,-13,-22,-4])]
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
theorem conclusion : AffineWireTree.Solves t435 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N435

namespace W113Vega13.C08.N436
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t436
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t436.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x2ee079cebcd86a,0x112011000011,[.raw 2 0x35f5ff5 6 0x13602013102]⟩,⟨2,0x5a56975c378878,0x111021000011,[.raw 2 0x357dff5 23 0x1360237353230022b0221021f02192e181610020f7313]⟩,⟨2,0x293a40cfe3f4c6,0x111012000011,[.raw 2 0x3577ff5 10 0x1360201350131013006]⟩,⟨2,0x32d0936456285c,0x10110201100,[.raw 2 0x3dd7f5f 12 0x12f020135020b0209020108]⟩,⟨2,0x475631e2b686cc,0x10110201110,[.raw 2 0x3dd7f57 10 0x127020135020b020906]⟩,⟨2,0x11d6be6886868c,0x1002100111100,[.raw 2 0x1fdf55f 6 0x13102013602]⟩,⟨2,0x4cf5d800d4ed8c,0x1010010000211,[.raw 2 0x1df7ff5 21 0x12c020a360a3405330a22021d021806110a010f11]⟩,⟨2,0x36f5350d03ecf4,0x1001100111200,[.raw 2 0x1f5f57f 21 0x131021436143514341430282d012b0a1e120e5511]⟩,⟨2,0x68221ac6ff5480,0x120101010011,[.raw 2 0x37dddf5 26 0x19635019630062b01290a21781d3c1002c50f01370209020306]⟩,⟨2,0x2ab0b2551a8004,0x110010000211,[.raw 2 0x35f7ff5 25 0x12d0205350a3405300a2e052c041d041804140611020e1915]⟩,⟨2,0x8ff4d4d93dd9c,0x110010000112,[.raw 2 0x35f7fd7 19 0x12d020534052e052c021d0217021404120f0f]⟩,⟨2,0xfc6e408534e2c,0x110010001102,[.raw 2 0x35f7f5f 21 0x133020a34052e0a2c041d02190217041408131911]⟩,⟨2,0x974d84585d868,0x1001101110012,[.raw 2 0x1f5d5f7 21 0xa34052e0a2c041d02190217041408131911013302]⟩,⟨2,0x9c4f3e45e9c94,0x1101001210001,[.raw 2 0x177ddfd 10 0x135020b020906012702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t436.length) := [(0x44c1e337ced008,1,14),(0x16b4b30a8300800,1,16),(0x1bcba7373536218,1,26),(0x14c37d92aaf25e8,1,30),(0x1d51e758f820fb0,1,31),(0xcbde45e0dfc,1,41),(0x12bfdc8f2734b8,1,42),(0x1d25f8bc9916148,3,15),(0x2035f130914e404,3,20),(0x125f2645be7a558,3,24),(0x7c3037746d934c,3,30),(0x7cbf0560d5b5cd0,3,31),(0x2a1fae98bacfca6,3,39),(0x4e7f105d890230,3,41),(0x59c8883aca714e,3,43),(0x357912dcf1cf8,13,29),(0x4649aa7c0e5248,13,36),(0x3233a3c2257170,13,39),(0xd0f074813315b4,14,45),(0x781387be6254e0,14,53),(0x48d3bfd0432a8,16,17),(0xf9c605b443cc8,16,29),(0x13564e1f7cf6b64,16,45),(0xeda69018e30174,16,51),(0x1f482078721348,16,52),(0x14d82790835a514,16,53),(0x29448a69a4ac08,17,17),(0x29dcaf63def7ec,17,48),(0x137ef270bd6ccc,17,50),(0x219034f214d3f8,17,53),(0x958ad6769b5cf4,18,45),(0xe7718cf06dee2c,18,53),(0x15349a8430e370,20,24),(0x1d2c833bc19ce4,20,52),(0x8e493ef2d8b392,21,54),(0xc1bc11eb66aa0,22,48),(0x87a7c93e90595c,22,54),(0x409cbf48d9d624,23,55),(0x5fb41624b75240,24,24),(0x6334784e4dd430,24,29),(0x133ff557f0a1f50,24,39),(0x197b1f0e19d5c,24,43),(0xdbc76b19a07e18,24,44),(0x2b777d975354f0,24,47),(0x3233a3c2257170,25,44),(0x1b980faea1db20,25,54),(0xfa76c9986413dc,26,53),(0x38062299681f0,29,29),(0xbddb2946e8c6c0,29,30),(0x488255554327c00,29,36),(0x11da6a33cf98a4,29,43),(0x1a66549bd80c640,29,48),(0x42fb342715f1b4,29,54),(0x8bc9e41c3243d4,29,55),(0x1d096187c0e6dc8,31,55),(0xe46e7efe08c7c8,32,36),(0x173ac666c842a8,33,48),(0x2bdc8473b832628,35,36),(0x3a2bed16630af38,35,48),(0x1fc76c8d44e414,36,43),(0x5b6fa78b659d928,36,55),(0x1281b7145de5f2,38,53),(0x4a24eee0f0da604,39,55),(0x4f1aa1d86ddc0,42,53),(0x1fc253ec4bcce,43,43),(0x2f4ceb2ae90bec,43,54),(0x182888e498ae1a,43,55),(0x7d8119655d9b98,44,44),(0x8828e4bb3ff038,44,48),(0x63c1aa1079face,44,51),(0x7793cba23035ee,45,50),(0xc215ad9040edfc,45,53),(0x4f4622160cbde0,47,55),(0x1560b5b23ac6670,48,50),(0xa65dc087e25404,48,51),(0x1058c6fd7d9d53a,51,53),(0x16aae8fde7f9e81,54,54),(0x15990bcef0c8b49,54,55)]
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
theorem conclusion : AffineWireTree.Solves t436 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N436

namespace W113Vega13.C08.N438
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t438
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t438.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 23 → CachedRows.Data := ![⟨2,0x7d1e09e03d2,0x1000100111200,[.raw 2 0x1fdf57f 25 0x13602053405330530052d0a23021d021b0219040e14091415]⟩,⟨2,0x4e0cc435faa,0x20110101100,[.raw 2 0x3fd775f 12 0x12f020137020c0209020108]⟩,⟨2,0x354d8d0578c,0x20110101110,[.raw 2 0x3fd7757 10 0x127020137020c020906]⟩,⟨2,0x10881fba1810,0x1000100121100,[.raw 2 0x1fdf75f 19 0x13602053305300a23041d02190218020d0a0f]⟩,⟨2,0xc0a96aaa31c,0x10110201110,[.raw 2 0x3dd7f57 10 0x127020135020b020906]⟩,⟨2,0xaa3e9758778,0x1001100111200,[.raw 2 0x1f5f57f 19 0x13102053705340a2d021f021e0219040e140f]⟩,⟨2,0x2af6b6c1252,0x110110201100,[.raw 2 0x35d7f5f 12 0x12f020b0401350209020106]⟩,⟨2,0xd989e96d4b0,0x1020110101100,[.raw 2 0x1fd775f 19 0x136012f012c01250203020b01370209020106]⟩,⟨2,0x8a9910e6ce8,0x121001010011,[.raw 2 0x377ddf5 19 0x13702090201060136012f012c01250203020b]⟩,⟨2,0x79ee0209490,0x121001010001,[.raw 2 0x377ddfd 27 0x13702090405360a350530052c0a270221021708140610020d2315]⟩,⟨2,0x74855464ade,0x1000110121100,[.raw 2 0x1fd775f 27 0x53619351930012b021f021916180a10020f3c1301370209020106]⟩,⟨2,0x43bfb3e9fac,0x110001020001,[.raw 2 0x35fdffd 23 0x1370205360a30061d061a041906180214021104101913]⟩,⟨2,0x28a706c274e,0x111001020001,[.raw 2 0x357dffd 25 0x1370209041e361e30012b021d021a0c190a180c1028013713]⟩,⟨2,0x13215cd14a60,0x111001020011,[.raw 2 0x357dff5 27 0x1370209020106053619351930012b021f021916180a10020f3c13]⟩,⟨2,0x7546eaf65b0,0x110112001110,[.raw 2 0x35d7f57 8 0x130020135020904]⟩,⟨2,0xc3751a43668,0x1101001210001,[.raw 2 0x177ddfd 10 0x135020b020906012702]⟩,⟨2,0x7bb8ab8ba28,0x1010010000211,[.raw 2 0x1df7ff5 10 0x12c020134020b020906]⟩,⟨2,0x135627f1b48,0x101101111200,[.raw 2 0x375d57f 10 0x134020b020906012c02]⟩,⟨2,0x68ad5e928e0,0x110010000211,[.raw 2 0x35f7ff5 25 0x12d0205350a3405300a2e052c041d041804140611020e1915]⟩,⟨2,0x20aa66c021f4,0x110010000112,[.raw 2 0x35f7fd7 19 0x12d02053605320a2e021d041702140213140f]⟩,⟨2,0xd6114235a4,0x110010001112,[.raw 2 0x35f7f57 19 0x1330201040535011d011b011801140112050d]⟩,⟨2,0x113a54946d5c,0x1001001210001,[.raw 2 0x1f7ddfd 21 0x13502090405330a22041e021d021802100a010f0f]⟩,⟨2,0x16f44ebea2c,0x1001001111002,[.raw 2 0x1f7d57f 21 0x12e0205330f2d1424021d021b0218021402131411]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t438.length) := [(0x1f7c2bc0f5c8,1,13),(0x870bf3f54930,1,14),(0x761f8f97eb34,1,16),(0x36c109990740,1,17),(0xbf93b1186cbc,3,13),(0x2bdf87c3e064,3,22),(0x2da2247ccca4,3,26),(0x31e8ed8c0598,3,33),(0x149762702a9a,3,40),(0x992632e484c,3,41),(0x100aa5eaa39e4,9,25),(0x98b79acb5594,11,17),(0x26af3f289ffaa,11,54),(0x637ee6550c76,12,45),(0x3d0faa2ae58,13,46),(0x3068bf969242,13,51),(0x742fca48f58,13,53),(0x26120462b7d6,13,55),(0x106b4a276e6c,14,14),(0x4c88af44cf8,14,45),(0x1d7c902ff18,16,22),(0x2b08e4b98df0,16,35),(0x390073f5d17c,16,45),(0xcef0061311c,16,51),(0x3345745e046,16,52),(0x10b0a1faab4c,16,53),(0x16d73890a4,18,19),(0x168c841e4380,18,29),(0x793b8b39e14,18,45),(0x1d4a628824ac,18,46),(0x385bc7bd3e9e,18,53),(0x17cc4462d1c6,19,53),(0x1feb1d2396a,19,54),(0x2cb4a2172b30,20,39),(0x171bfc1d77a0,22,36),(0x6bf666c3520,24,24),(0x4d5e93b2f0c,24,25),(0x2d3fe11fc2,24,43),(0x286b01fddb82,24,46),(0x2be94e6ce70c,24,52),(0x44b0743dfae,24,53),(0x1df6fbf485a2,24,54),(0x21103f743020,25,25),(0x233ed590240,25,29),(0x1813729ae186,25,44),(0x3b6eddcb1b5a,25,55),(0x2fb48c136488,29,29),(0x13463459cd48,29,30),(0x1818f025c01c,29,36),(0xd9c5509408a,29,39),(0x5522d3ec0,29,40),(0x1a3c50484a8,29,53),(0x1e3109dd1910,31,51),(0x1b9fcff8d6b4,33,51),(0x17eef30614e60,35,36),(0xaa815a06e6d2,35,48),(0x32aa69727f54,36,46),(0xa5de5958ca5e,36,53),(0x3c309e8333cf,37,47),(0x3aeb4946d209,37,53),(0xeeaf366c9f,41,51),(0x4c133965d90,42,51),(0x190213bf340,43,51),(0xfb034b5e624,44,55),(0x6f7e223837fd,45,54),(0x9a77c841a9a8,48,52),(0x2d3828988d6,48,55),(0x52d5e0481a58,51,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 70
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t438 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N438

namespace W113Vega13.C08.N439
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t439
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t439.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x4569d,0x10110201100,[.raw 2 0x3dd7f5f 12 0x12f020135020b0209020108]⟩,⟨2,0x2e427,0x1000100121100,[.raw 2 0x1fdf75f 19 0x13602053305300a23041d02190218020d0a0f]⟩,⟨2,15938,0x10110201110,[.raw 2 0x3dd7f57 10 0x127020135020b020906]⟩,⟨2,0x1e2ac,0x1000100111200,[.raw 2 0x1fdf57f 25 0x13602053405330530052d0a23021d021b0219040e14091415]⟩,⟨2,15904,0x1001100111200,[.raw 2 0x1f5f57f 23 0x1310205350534053305300a2d021e021d0219040e1413]⟩,⟨2,68225,0x1010010000211,[.raw 2 0x1df7ff5 10 0x12c020134020b020906]⟩,⟨2,65517,0x1101001210001,[.raw 2 0x177ddfd 10 0x135020b020906012702]⟩,⟨2,52038,0x111011020011,[.raw 2 0x3575ff5 19 0x53305300a23041d02190218020d0a0f013602]⟩,⟨2,4730,0x1101001210011,[.raw 2 0x177ddf5 12 0x135020b0209020108012f02]⟩,⟨2,16560,0x110001210001,[.raw 2 0x35fddfd 21 0xf3505330a2f14230220061d020d140b1411013702]⟩,⟨2,0x1f0b9,0x110010000112,[.raw 2 0x35f7fd7 19 0x12d02053605320a2e021d041702140213140f]⟩,⟨2,2719,0x110010001112,[.raw 2 0x35f7f57 29 0x1330201040537233505320a31052e012a0e1d08180617021402123717]⟩,⟨2,15703,0x110010000211,[.raw 2 0x35f7ff5 25 0x12d0205350a3405300a2e052c041d041804140611020e1915]⟩,⟨2,18146,0x110101010012,[.raw 2 0x35dddf7 28 0x19635019630062b01290a21781d3c1002c50f013701350133020908]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t439.length) := [(3144,0,0),(5736,0,1),(5113,0,2),(5844,0,3),(6252,0,4),(5024,0,5),(5811,0,6),(6072,0,7),(6020,0,8),(5652,0,9),(7157,0,10),(5898,0,11),(4864,0,12),(3187,1,1),(5260,1,2),(5836,1,3),(6193,1,4),(5387,1,5),(6473,1,6),(5389,1,7),(6557,1,8),(6351,1,9),(6345,1,10),(5988,1,11),(0xa6e11,1,12),(0x90130,1,37),(2595,2,2),(5856,2,3),(6674,2,4),(6558,2,5),(4842,2,6),(7482,2,7),(4572,2,8),(5337,2,9),(6328,2,10),(5304,2,11),(6360,2,12),(2941,3,3),(5859,3,4),(5877,3,5),(5848,3,6),(0x2beafc,3,7),(5874,3,8),(5868,3,9),(5837,3,10),(5845,3,11),(5876,3,12),(0xa0eb4,3,13),(0xbc928,3,15),(0x8d39c,3,18),(0x3f379,3,23),(0x6f4b5,3,24),(0x80412,3,27),(0x31588,3,29),(0x44c75,3,32),(0x172d8f,3,36),(9855,3,40),(38926,3,43),(2365,4,4),(5351,4,5),(6819,4,6),(4445,4,7),(7129,4,8),(6039,4,9),(5734,4,10),(5946,4,11),(5755,4,12),(3419,5,5),(5685,5,6),(6312,5,7),(5899,5,8),(5728,5,9),(5173,5,10),(4817,5,11),(6902,5,12),(3145,6,6),(5687,6,7),(5723,6,8),(6393,6,9),(6116,6,10),(6197,6,11),(5463,6,12),(2830,7,7),(5907,7,8),(5494,7,9),(4801,7,10),(5621,7,11),(6464,7,12),(2852,8,8),(6826,8,9),(5696,8,10),(5916,8,11),(5323,8,12),(3336,9,9),(6088,9,10),(5128,9,11),(5490,9,12),(0x54418,9,16),(0xd1f65,9,47),(2451,10,10),(7701,10,11),(5153,10,12),(3309,11,11),(5469,11,12),(0x106af3,11,53),(3595,12,12),(0x12d5df,12,45),(14908,13,35),(3916,13,51),(27155,13,53),(0x432b2,16,44),(5954,16,51),(0x877fa,16,52),(0x27781,17,53),(0x20254,18,35),(0x23c41,20,24),(16564,20,25),(0x55eca,20,48),(0xff81c,20,51),(81954,20,55),(0x556d3,24,53),(15247,25,29),(0x64216,25,53),(0x2841e,29,34),(0x183346,29,36),(0x30322,29,37),(403,29,40),(0x4a0b0,29,47),(0x76f8f,29,51),(0x53c04,29,53),(0xa6b04,29,55),(0x451522,35,36),(68635,35,37),(54807,35,40),(0x140ba9,35,48),(0x3f86c,35,51),(0x33e44b,35,55),(0x45f00,36,49),(69524,36,52),(45556,36,54),(81362,37,51),(78709,37,52),(4922,38,51),(1641,43,53),(0xc2bde,44,47),(0x829e7,44,55),(0xdd351,48,51),(67265,48,52),(0x3f967,48,54),(0x27afb,49,55),(0x23125,50,52),(0x1dd8ec,51,53),(53240,53,53),(0xb564a,54,54),(0x41a0c,54,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(423,![2,1,4,0,-4,0,2,-4,1,0,-3,2,1]),(280,![17,13,38,0,-38,-1,17,-40,6,-2,-27,23,14]),(329,![14,8,-11,0,23,3,-40,0,-7,4,-27,33,12]),(186,![40,1,-38,0,28,-24,28,-40,10,-12,8,6,-24]),(46796,![1,0,2,0,0,0,0,-2,0,0,-4,3,0]),(1501,![10,3,20,0,-1,0,1,-16,0,4,-40,35,4]),(0x28cec,![4,4,-2,0,-1,-1,1,2,-4,1,-1,0,3]),(2201,![25,-27,18,0,-15,-23,-21,15,-27,-40,26,29,-17]),(1261,![22,25,-27,0,15,-38,21,-28,22,19,27,27,-40]),(611,![4,-10,-17,0,9,2,-13,22,9,12,12,-40,-21]),(409,![10,14,-28,0,39,15,-27,15,-40,13,-24,22,2])]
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
theorem conclusion : AffineWireTree.Solves t439 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N439

namespace W113Vega13.C08
open QuadraticCertificate FlatCases
theorem solve439 : AffineWireTree.Solves t439 goal := N439.conclusion
theorem solve438 : AffineWireTree.Solves t438 goal := N438.conclusion
theorem solve437 : AffineWireTree.Solves t437 goal := AffineWireTree.combine t437 l437 goal solve438 solve439
theorem solve436 : AffineWireTree.Solves t436 goal := N436.conclusion
theorem solve435 : AffineWireTree.Solves t435 goal := N435.conclusion
theorem solve434 : AffineWireTree.Solves t434 goal := AffineWireTree.combine t434 l434 goal solve435 solve436
theorem solve433 : AffineWireTree.Solves t433 goal := AffineWireTree.combine t433 l433 goal solve434 solve437
theorem solve432 : AffineWireTree.Solves t432 goal := N432.conclusion
theorem solve431 : AffineWireTree.Solves t431 goal := N431.conclusion
theorem solve430 : AffineWireTree.Solves t430 goal := N430.conclusion
theorem solve429 : AffineWireTree.Solves t429 goal := AffineWireTree.combine t429 l429 goal solve430 solve431
theorem solve428 : AffineWireTree.Solves t428 goal := AffineWireTree.combine t428 l428 goal solve429 solve432
theorem solve427 : AffineWireTree.Solves t427 goal := N427.conclusion
theorem solve426 : AffineWireTree.Solves t426 goal := N426.conclusion
theorem solve425 : AffineWireTree.Solves t425 goal := AffineWireTree.combine t425 l425 goal solve426 solve427
theorem solve424 : AffineWireTree.Solves t424 goal := AffineWireTree.combine t424 l424 goal solve425 solve428
theorem solve423 : AffineWireTree.Solves t423 goal := N423.conclusion
theorem solve422 : AffineWireTree.Solves t422 goal := N422.conclusion
theorem solve421 : AffineWireTree.Solves t421 goal := AffineWireTree.combine t421 l421 goal solve422 solve423
theorem solve420 : AffineWireTree.Solves t420 goal := AffineWireTree.combine t420 l420 goal solve421 solve424
theorem solve419 : AffineWireTree.Solves t419 goal := AffineWireTree.combine t419 l419 goal solve420 solve433
theorem solve418 : AffineWireTree.Solves t418 goal := N418.conclusion
theorem solve417 : AffineWireTree.Solves t417 goal := N417.conclusion
theorem solve416 : AffineWireTree.Solves t416 goal := AffineWireTree.combine t416 l416 goal solve417 solve418
theorem solve415 : AffineWireTree.Solves t415 goal := N415.conclusion
theorem solve414 : AffineWireTree.Solves t414 goal := N414.conclusion
theorem solve413 : AffineWireTree.Solves t413 goal := N413.conclusion
theorem solve412 : AffineWireTree.Solves t412 goal := N412.conclusion
theorem solve411 : AffineWireTree.Solves t411 goal := AffineWireTree.combine t411 l411 goal solve412 solve413
theorem solve410 : AffineWireTree.Solves t410 goal := AffineWireTree.combine t410 l410 goal solve411 solve414
theorem solve409 : AffineWireTree.Solves t409 goal := AffineWireTree.combine t409 l409 goal solve410 solve415
theorem solve408 : AffineWireTree.Solves t408 goal := AffineWireTree.combine t408 l408 goal solve409 solve416
theorem solve407 : AffineWireTree.Solves t407 goal := N407.conclusion
theorem solve406 : AffineWireTree.Solves t406 goal := N406.conclusion
theorem solve405 : AffineWireTree.Solves t405 goal := N405.conclusion
theorem solve404 : AffineWireTree.Solves t404 goal := AffineWireTree.combine t404 l404 goal solve405 solve406
theorem solve403 : AffineWireTree.Solves t403 goal := AffineWireTree.combine t403 l403 goal solve404 solve407
theorem solve402 : AffineWireTree.Solves t402 goal := N402.conclusion
theorem solve401 : AffineWireTree.Solves t401 goal := AffineWireTree.combine t401 l401 goal solve402 solve403
theorem solve400 : AffineWireTree.Solves t400 goal := N400.conclusion
theorem solve399 : AffineWireTree.Solves t399 goal := AffineWireTree.combine t399 l399 goal solve400 solve401
theorem solve398 : AffineWireTree.Solves t398 goal := N398.conclusion
theorem solve397 : AffineWireTree.Solves t397 goal := N397.conclusion
theorem solve396 : AffineWireTree.Solves t396 goal := AffineWireTree.combine t396 l396 goal solve397 solve398
theorem solve395 : AffineWireTree.Solves t395 goal := AffineWireTree.combine t395 l395 goal solve396 solve399
theorem solve394 : AffineWireTree.Solves t394 goal := N394.conclusion
theorem solve393 : AffineWireTree.Solves t393 goal := AffineWireTree.combine t393 l393 goal solve394 solve395
theorem solve392 : AffineWireTree.Solves t392 goal := N392.conclusion
theorem solve391 : AffineWireTree.Solves t391 goal := N391.conclusion
theorem solve390 : AffineWireTree.Solves t390 goal := AffineWireTree.combine t390 l390 goal solve391 solve392
theorem solve389 : AffineWireTree.Solves t389 goal := N389.conclusion
theorem solve388 : AffineWireTree.Solves t388 goal := AffineWireTree.combine t388 l388 goal solve389 solve390
theorem solve387 : AffineWireTree.Solves t387 goal := N387.conclusion
theorem solve386 : AffineWireTree.Solves t386 goal := AffineWireTree.combine t386 l386 goal solve387 solve388
theorem solve385 : AffineWireTree.Solves t385 goal := N385.conclusion
theorem solve384 : AffineWireTree.Solves t384 goal := N384.conclusion
theorem solve383 : AffineWireTree.Solves t383 goal := AffineWireTree.combine t383 l383 goal solve384 solve385
theorem solve382 : AffineWireTree.Solves t382 goal := AffineWireTree.combine t382 l382 goal solve383 solve386
theorem solve381 : AffineWireTree.Solves t381 goal := AffineWireTree.combine t381 l381 goal solve382 solve393
theorem solve380 : AffineWireTree.Solves t380 goal := AffineWireTree.combine t380 l380 goal solve381 solve408
theorem solve379 : AffineWireTree.Solves t379 goal := N379.conclusion
theorem solve378 : AffineWireTree.Solves t378 goal := N378.conclusion
theorem solve377 : AffineWireTree.Solves t377 goal := AffineWireTree.combine t377 l377 goal solve378 solve379
theorem solve376 : AffineWireTree.Solves t376 goal := N376.conclusion
theorem solve375 : AffineWireTree.Solves t375 goal := N375.conclusion
theorem solve374 : AffineWireTree.Solves t374 goal := N374.conclusion
theorem solve373 : AffineWireTree.Solves t373 goal := N373.conclusion
theorem solve372 : AffineWireTree.Solves t372 goal := AffineWireTree.combine t372 l372 goal solve373 solve374
theorem solve371 : AffineWireTree.Solves t371 goal := N371.conclusion
theorem solve370 : AffineWireTree.Solves t370 goal := AffineWireTree.combine t370 l370 goal solve371 solve372
theorem solve369 : AffineWireTree.Solves t369 goal := N369.conclusion
theorem solve368 : AffineWireTree.Solves t368 goal := AffineWireTree.combine t368 l368 goal solve369 solve370
theorem solve367 : AffineWireTree.Solves t367 goal := AffineWireTree.combine t367 l367 goal solve368 solve375
theorem solve366 : AffineWireTree.Solves t366 goal := N366.conclusion
theorem solve365 : AffineWireTree.Solves t365 goal := AffineWireTree.combine t365 l365 goal solve366 solve367
theorem solve364 : AffineWireTree.Solves t364 goal := AffineWireTree.combine t364 l364 goal solve365 solve376
theorem solve363 : AffineWireTree.Solves t363 goal := AffineWireTree.combine t363 l363 goal solve364 solve377
theorem solve362 : AffineWireTree.Solves t362 goal := AffineWireTree.combine t362 l362 goal solve363 solve380
theorem solve361 : AffineWireTree.Solves t361 goal := AffineWireTree.combine t361 l361 goal solve362 solve419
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

theorem solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H4_R1_H2_R1.H1 := by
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
    have v2 : Valid t2 x := by
      refine push_valid 38 t1 ⟨l1, false⟩ x v1 ?_
      change 0 ≤ evalLinear l1 x
      rw [e1]
      exact hpos 3207 (by decide)
    have e2 : evalLinear l2 x = signedMass w 3462 := eval_mask w 3462 l2 (by decide +kernel)
    have v306 : Valid t306 x := by
      refine push_valid 38 t2 ⟨negLinear l2, true⟩ x v2 ?_
      change 0 < evalLinear (negLinear l2) x
      rw [evalLinear_neg, e2]
      exact neg_pos.mpr (hneg 3462 (by decide))
    have e306 : evalLinear l306 x = signedMass w 6739 := eval_mask w 6739 l306 (by decide +kernel)
    have v328 : Valid t328 x := by
      refine push_valid 38 t306 ⟨negLinear l306, true⟩ x v306 ?_
      change 0 < evalLinear (negLinear l306) x
      rw [evalLinear_neg, e306]
      exact neg_pos.mpr (hneg 6739 (by decide))
    have e328 : evalLinear l328 x = signedMass w 3534 := eval_mask w 3534 l328 (by decide +kernel)
    have v329 : Valid t329 x := by
      refine push_valid 38 t328 ⟨l328, false⟩ x v328 ?_
      change 0 ≤ evalLinear l328 x
      rw [e328]
      exact hpos 3534 (by decide)
    have e329 : evalLinear l329 x = signedMass w 3267 := eval_mask w 3267 l329 (by decide +kernel)
    have v359 : Valid t359 x := by
      refine push_valid 38 t329 ⟨negLinear l329, true⟩ x v329 ?_
      change 0 < evalLinear (negLinear l329) x
      rw [evalLinear_neg, e329]
      exact neg_pos.mpr (hneg 3267 (by decide))
    have e359 : evalLinear l359 x = signedMass w 3405 := eval_mask w 3405 l359 (by decide +kernel)
    have v360 : Valid t360 x := by
      refine push_valid 38 t359 ⟨l359, false⟩ x v359 ?_
      change 0 ≤ evalLinear l359 x
      rw [e359]
      exact hpos 3405 (by decide)
    have e360 : evalLinear l360 x = signedMass w 3213 := eval_mask w 3213 l360 (by decide +kernel)
    have v361 : Valid t361 x := by
      refine push_valid 38 t360 ⟨l360, false⟩ x v360 ?_
      change 0 ≤ evalLinear l360 x
      rw [e360]
      exact hpos 3213 (by decide)
    exact solve361 x (fun j => hw.nonneg _) (weights_mass w hw) v361
  obtain ⟨s, h0, hm, he⟩ := hs
  refine ⟨s, h0, hm, ?_⟩
  rw [quadratic_eq_classical] at he
  exact he
end W113Vega13.PhysicalCase

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H4_R1_H2_R1.H1 := W113Vega13.PhysicalCase.solution
