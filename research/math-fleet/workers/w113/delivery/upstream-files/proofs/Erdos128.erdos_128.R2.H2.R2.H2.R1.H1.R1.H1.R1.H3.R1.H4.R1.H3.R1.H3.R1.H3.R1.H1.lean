import OMAReductions.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H3_R1_H3_R1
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
def t2140 := AffineClosure.positive t2139 l2139
def l2140 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,-1,1]
def t2232 := AffineClosure.negative t2140 l2140
def l2232 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,-1]
def t2236 := AffineClosure.negative t2232 l2232
def l2236 : Linear 13 := ![1,1,1,-1,-1,-1,1,1,-1,-1,1,1,-1]
def t2237 := AffineClosure.positive t2236 l2236
def l2237 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,1]
def t2238 := AffineClosure.positive t2237 l2237
def l2238 : Linear 13 := ![1,1,-1,-1,-1,-1,1,1,1,-1,1,1,-1]
def t2239 := AffineClosure.positive t2238 l2238
def l2239 : Linear 13 := ![-1,1,-1,1,1,-1,1,-1,1,-1,1,1,-1]
def t2240 := AffineClosure.positive t2239 l2239
def l2240 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,1]
def t2241 := AffineClosure.positive t2240 l2240
def l2241 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,1,-1,1,1,-1]
def t2242 := AffineClosure.positive t2241 l2241
def t2243 := AffineClosure.negative t2241 l2241
def l2243 : Linear 13 := ![-1,1,-1,1,1,1,-1,-1,1,1,-1,-1,1]
def t2244 := AffineClosure.positive t2243 l2243
def t2245 := AffineClosure.negative t2243 l2243
def l2245 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,1,1,-1,1,-1]
def t2246 := AffineClosure.positive t2245 l2245
def t2247 := AffineClosure.negative t2245 l2245
def t2248 := AffineClosure.negative t2240 l2240
def t2249 := AffineClosure.negative t2239 l2239
def l2249 : Linear 13 := ![-1,1,1,-1,-1,1,-1,1,-1,1,-1,-1,1]
def t2250 := AffineClosure.positive t2249 l2249
def t2251 := AffineClosure.negative t2249 l2249
def l2251 : Linear 13 := ![-1,-1,-1,-1,1,1,1,1,-1,1,-1,1,-1]
def t2252 := AffineClosure.positive t2251 l2251
def l2252 : Linear 13 := ![-1,-1,-1,1,1,1,-1,1,-1,1,-1,-1,1]
def t2253 := AffineClosure.positive t2252 l2252
def t2254 := AffineClosure.negative t2252 l2252
def l2254 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,1,1,1,-1]
def t2255 := AffineClosure.positive t2254 l2254
def l2255 : Linear 13 := ![-1,-1,1,-1,1,1,-1,-1,1,-1,-1,-1,1]
def t2256 := AffineClosure.positive t2255 l2255
def l2256 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,1,1,-1,1,-1]
def t2257 := AffineClosure.positive t2256 l2256
def l2257 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,-1,-1,-1,1]
def t2258 := AffineClosure.positive t2257 l2257
def l2258 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,-1,1,1,-1]
def t2259 := AffineClosure.positive t2258 l2258
def t2260 := AffineClosure.negative t2258 l2258
def t2261 := AffineClosure.negative t2257 l2257
def l2261 : Linear 13 := ![-1,-1,-1,-1,1,1,-1,1,-1,1,-1,1,1]
def t2262 := AffineClosure.positive t2261 l2261
def t2263 := AffineClosure.negative t2261 l2261
def l2263 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,1]
def t2264 := AffineClosure.positive t2263 l2263
def t2265 := AffineClosure.negative t2263 l2263
def t2266 := AffineClosure.negative t2256 l2256
def l2266 : Linear 13 := ![1,1,-1,1,1,1,-1,-1,-1,1,-1,-1,1]
def t2267 := AffineClosure.positive t2266 l2266
def t2268 := AffineClosure.negative t2266 l2266
def l2268 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,-1,1,1,-1]
def t2269 := AffineClosure.positive t2268 l2268
def t2270 := AffineClosure.negative t2268 l2268
def l2270 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,-1,1,1,1,-1]
def t2271 := AffineClosure.positive t2270 l2270
def t2272 := AffineClosure.negative t2270 l2270
def t2273 := AffineClosure.negative t2255 l2255
def l2273 : Linear 13 := ![1,-1,-1,1,-1,1,-1,1,-1,1,-1,1,1]
def t2274 := AffineClosure.positive t2273 l2273
def t2275 := AffineClosure.negative t2273 l2273
def l2275 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,-1,1,1,-1]
def t2276 := AffineClosure.positive t2275 l2275
def t2277 := AffineClosure.negative t2275 l2275
def l2277 : Linear 13 := ![1,-1,-1,1,1,-1,1,1,-1,1,-1,1,1]
def t2278 := AffineClosure.positive t2277 l2277
def l2278 : Linear 13 := ![1,-1,-1,-1,1,1,-1,1,-1,1,-1,-1,1]
def t2279 := AffineClosure.positive t2278 l2278
def l2279 : Linear 13 := ![-1,1,-1,1,1,1,-1,-1,1,1,-1,-1,1]
def t2280 := AffineClosure.positive t2279 l2279
def t2281 := AffineClosure.negative t2279 l2279
def l2281 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,1,1,-1,1,-1]
def t2282 := AffineClosure.positive t2281 l2281
def t2283 := AffineClosure.negative t2281 l2281
def t2284 := AffineClosure.negative t2278 l2278
def t2285 := AffineClosure.negative t2277 l2277
def t2286 := AffineClosure.negative t2254 l2254
def t2287 := AffineClosure.negative t2251 l2251
def l2287 : Linear 13 := ![1,1,-1,1,1,-1,1,1,-1,1,-1,-1,1]
def t2288 := AffineClosure.positive t2287 l2287
def l2288 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,1,1,-1]
def t2289 := AffineClosure.positive t2288 l2288
def l2289 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,1]
def t2290 := AffineClosure.positive t2289 l2289
def t2291 := AffineClosure.negative t2289 l2289
def t2292 := AffineClosure.negative t2288 l2288
def t2293 := AffineClosure.negative t2287 l2287
def l2293 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,-1,1,1,1,-1]
def t2294 := AffineClosure.positive t2293 l2293
def t2295 := AffineClosure.negative t2293 l2293
def t2296 := AffineClosure.negative t2238 l2238
def l2296 : Linear 13 := ![-1,1,1,1,-1,1,-1,1,-1,1,-1,1,1]
def t2297 := AffineClosure.positive t2296 l2296
def l2297 : Linear 13 := ![-1,-1,-1,1,1,1,-1,1,-1,1,-1,-1,1]
def t2298 := AffineClosure.positive t2297 l2297
def t2299 := AffineClosure.negative t2297 l2297
def l2299 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,1,-1,1,1,-1]
def t2300 := AffineClosure.positive t2299 l2299
def t2301 := AffineClosure.negative t2299 l2299
def l2301 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,1,-1,-1,1]
def t2302 := AffineClosure.positive t2301 l2301
def t2303 := AffineClosure.negative t2301 l2301
def t2304 := AffineClosure.negative t2296 l2296
def l2304 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,1,-1,1,1,-1]
def t2305 := AffineClosure.positive t2304 l2304
def l2305 : Linear 13 := ![1,-1,-1,1,1,1,-1,-1,-1,1,-1,-1,1]
def t2306 := AffineClosure.positive t2305 l2305
def t2307 := AffineClosure.negative t2305 l2305
def l2307 : Linear 13 := ![1,-1,1,1,-1,-1,-1,1,1,-1,1,1,-1]
def t2308 := AffineClosure.positive t2307 l2307
def l2308 : Linear 13 := ![1,-1,1,-1,-1,-1,-1,1,1,-1,1,1,-1]
def t2309 := AffineClosure.positive t2308 l2308
def l2309 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,1,1,1,-1]
def t2310 := AffineClosure.positive t2309 l2309
def l2310 : Linear 13 := ![-1,1,1,1,-1,-1,1,-1,1,-1,1,1,-1]
def t2311 := AffineClosure.positive t2310 l2310
def t2312 := AffineClosure.negative t2310 l2310
def t2313 := AffineClosure.negative t2309 l2309
def t2314 := AffineClosure.negative t2308 l2308
def t2315 := AffineClosure.negative t2307 l2307
def l2315 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,1,-1,-1,1]
def t2316 := AffineClosure.positive t2315 l2315
def t2317 := AffineClosure.negative t2315 l2315
def t2318 := AffineClosure.negative t2304 l2304
end W113Vega13.C08

namespace W113Vega13.C08.N2242
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2242
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2242.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x1e12d54d5f4b9f68e0,0x2110010000111,[.raw 2 0x35f7fd5 10 0x13302012f012e012c06]⟩,⟨2,0x4157412ac1d20ff850,0x101101210000,[.raw 2 0x375ddff 23 0x1300202932d082b032a281f28160a1528120a1002ac11]⟩,⟨2,0x40d5e9dd6f8c7eff98,0x110012000111,[.raw 2 0x35f7fd5 10 0x13202012f012e012c06]⟩,⟨2,0x246050ad9065a7d604,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13602012c02]⟩,⟨2,0x19d3c1d8024c83f4c,0x1210010000111,[.raw 2 0x1df7fd5 6 0x13302012c02]⟩,⟨2,0x4f377c4ff34519f0ec,0x1010010201111,[.raw 2 0x1df7f55 23 0x2932d082b032a281f28160a1528120a1002ac11013002]⟩,⟨2,0xc8c629892c73373fc,0x1012010001111,[.raw 2 0x1df7f55 8 0x136020304013002]⟩,⟨2,0x367ef86f383b2c5f98,0x1000100111200,[.raw 2 0x1fdf57f 10 0x12f0201360132012c06]⟩,⟨2,0x51b52447eb21ddc49c,0x2000100111100,[.raw 2 0x3fdf55f 10 0x12f020133012e012c06]⟩,⟨2,0x1efbc14aa832f2c294,0x1000100121100,[.raw 2 0x1fdf75f 37 0x12f020293370196327d3001fa2e01962c0b2b062601fa233c1d321a0a190a163c0d03a91b]⟩,⟨2,0x1e51d3f2ef84511d64,0x1000200111100,[.raw 2 0x1fff55f 32 0x12f0202de3701af3402c53002c52e062b01280a1d501b0a194616461204a617]⟩,⟨2,0x548cd9d7f576946390,0x110210001111,[.raw 2 0x35f7f55 27 0x29337082b032a281f0a1b281628120a1002ac110130012f012e06]⟩,⟨2,0x42aabf7dce5327b16c,0x100102111100,[.raw 2 0x37df55f 10 0x132012f012c06012e02]⟩,⟨2,0x5ef0fbd23778e18624,0x1001201110001,[.raw 2 0x1f7d5fd 15 0x192f192e192c012b012a190b013702]⟩,⟨2,0x5554c57469be0cb03c,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2242.length) := [(0x129eb9092081d1bd3d0,1,13),(0x100c3324aa4fda2ce0,1,40),(0x2792d1f0aaea2674300,3,13),(0x16053a3dfa0562c39c,3,38),(0x48b3fb59341421f9f0,3,40),(0xd7de23886a55f15758,13,35),(0x6a788c5792e47c0644,13,45),(0x2220f18e901a02b1c,13,53),(0x1cdb3d75aee9177080,15,47),(0x13f828d982ab6ddfb2,16,43),(0x8c2bc4bef51ceb8c8,17,35),(0x8ca2acc11ea80c26c8,17,44),(0x5e5363528de9215834,17,47),(0x13518fc5142e948f08,17,53),(0x526b70a2301df16788,18,35),(0x10cf194bfd06bc14dc,18,47),(0x1d37553511e9ea4708,19,19),(0x755627aee6080e6790,19,47),(0x9c5ebf067a15d6f498,19,51),(0x31b411d3a9bb22f94,19,53),(0xfbad35be4fdabb310,20,35),(0x16e0d565684408a46,20,43),(0x34bd643f8e505e60554,20,45),(0x450ebe03fc0cd2d1b0,20,48),(0x37b1bb857ca45e9890,21,46),(0xb626b4cc7e2d4c79d0,21,55),(0x99c365dcdbad4d5e8,22,22),(0xe691ef4d289135bd70,22,35),(0x1ab051b23044c52bbc,22,43),(0x2fe31cee43432862bc,22,45),(0x7c1213ce07f2975c74,22,46),(0x153cc89d229366910e0,23,48),(0xc61732de966984fa0,24,25),(0xa5200dae7940f8e5a4,24,39),(0x789a7203d193363ba0,24,45),(0x2c53cd01babc379b8,25,25),(0x53b8325ca80cae70,25,29),(0xbdc9bc8ebff344210,25,43),(0x6f09303b653be5aff4,25,46),(0x1a11c725456d635900,26,34),(0x2c1bbb72db7b285880,26,51),(0x296c67bcf2cd9d40fc,26,53),(0x22ff405e88f0c81f1c8,27,46),(0x6c6bd4b54d85216bc,27,53),(0xc0dbafb8cbe8ba130,29,30),(0x12544a77cd5589932e0,29,35),(0x1281e667d0ca030228,29,45),(0x39f54b7313638bcd0b0,30,55),(0xdd03ea1dbc61aa8aa,31,43),(0x1bd444270a069900,32,32),(0x91d05cbac047ef88d8,32,48),(0x39f6ce6220e5be0c64,33,48),(0x41769956c2ac6ff38,33,53),(0xcadb404a67b2fffa3c,33,55),(0x95f86c10424083210,35,38),(0x1801eaa06b5983b8,35,41),(0x391fe66308ed9f02ac,35,42),(0x113532255b2495af2,38,39),(0xb381d531b56d30138,38,55),(0x168fa7a338413cd7a5e,39,39),(0x4de63c66abb5cc4f6,39,40),(0x14fa38407a0ec9d0eb,39,43),(0x25624b3c09f083d80,40,43),(0x1d985305325a9ae742,40,46),(0x2fae2ae03a03c50c8,40,47),(0x21ac882fb9461d479,41,43),(0x11af2d2250ffb1a6c4,41,53),(0x30c6eb8f542bd5d26,41,55),(0x195facb689be5aa55e,42,48),(0x1f585bf91995543b36,42,55),(0xd5317168b26d1e16,43,43),(0x8aa8799e8cb92750b,43,45),(0x19bf0226318c351641,43,46),(0x167f8517a1e1721cca,43,53),(0x3e1e906faeb027390c,43,55),(0x17db35a4b88c4d6eb4,46,46),(0x1754cef2ac87409f2bc,51,51)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t2242 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2242

namespace W113Vega13.C08.N2244
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2244
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2244.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,81816,0x1001102111000,[.raw 2 0x1f5f57f 10 0x12f012e012c06013202]⟩,⟨2,4564,0x201101111000,[.raw 2 0x3f5d57f 6 0x12c02013302]⟩,⟨2,10794,0x1001102110000,[.raw 2 0x1f5f5ff 12 0x130012f012e060132020304]⟩,⟨2,33729,0x1001100110200,[.raw 2 0x1f5f5ff 12 0x1360130012f060132020304]⟩,⟨2,0x27e9b,0x2000100111100,[.raw 2 0x3fdf55f 8 0x12f02012e020b04]⟩,⟨2,0x2bdca,0x1000100111200,[.raw 2 0x1fdf57f 10 0x12f0201360132012c06]⟩,⟨2,34426,0x111211000011,[.raw 2 0x3575ff5 10 0x1360134012c06012f02]⟩,⟨2,69818,0x1001001210001,[.raw 2 0x1f7ddfd 8 0x137020127020b04]⟩,⟨2,49847,0x1101001210001,[.raw 2 0x177ddfd 8 0x137020b04012702]⟩,⟨2,51721,0x2110010000111,[.raw 2 0x35f7fd5 10 0x13302012f012e012c06]⟩,⟨2,74608,0x1210010000111,[.raw 2 0x1df7fd5 6 0x13302012c02]⟩,⟨2,29664,0x110012001111,[.raw 2 0x35f7f55 12 0x1320203040130012f012e06]⟩,⟨2,3194,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13602012c02]⟩,⟨2,62604,0x110110201110,[.raw 2 0x35d7f57 8 0x127020b04013702]⟩,⟨2,0x21c84,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,11700,0x110211001011,[.raw 2 0x35f5f75 12 0x13402030401360130012f06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2244.length) := [(1308,0,0),(1805,0,1),(1906,0,2),(2382,0,3),(2881,0,4),(2076,0,5),(1987,0,6),(2270,0,7),(2480,0,8),(1755,0,9),(2418,0,10),(2363,0,11),(2082,0,12),(1229,1,1),(2197,1,2),(2365,1,3),(1668,1,4),(2307,1,5),(2798,1,6),(2455,1,7),(2151,1,8),(2848,1,9),(2305,1,10),(2096,1,11),(2559,1,12),(1468,2,2),(2346,2,3),(1757,2,4),(2694,2,5),(1748,2,6),(2176,2,7),(2593,2,8),(1691,2,9),(2176,2,10),(2971,2,11),(2134,2,12),(1067,3,3),(2323,3,4),(2152,3,5),(0x8fc79,3,6),(2153,3,7),(2194,3,8),(2142,3,9),(2204,3,10),(2224,3,11),(2158,3,12),(0x329d2,3,13),(0x74883,3,17),(0x9d74f,3,24),(0x18e17b,3,36),(45496,3,38),(0x18fc2,3,43),(0x35fad7,3,46),(0x164e43,3,47),(0x150e20,3,53),(813,4,4),(2274,4,5),(3227,4,6),(2865,4,7),(1659,4,8),(3326,4,9),(2415,4,10),(2324,4,11),(2067,4,12),(1217,5,5),(1682,5,6),(2080,5,7),(2454,5,8),(1716,5,9),(2164,5,10),(2491,5,11),(2262,5,12),(1130,6,6),(1922,6,7),(2370,6,8),(2129,6,9),(2311,6,10),(1266,6,11),(2550,6,12),(921,7,7),(2331,7,8),(1847,7,9),(2104,7,10),(2155,7,11),(2418,7,12),(996,8,8),(2487,8,9),(2148,8,10),(2675,8,11),(2133,8,12),(1111,9,9),(2233,9,10),(1122,9,11),(2823,9,12),(0x35a98,9,46),(1071,10,10),(2263,10,11),(2276,10,12),(1438,11,11),(1687,11,12),(9543,11,43),(0x1be01,11,46),(0x1476d0,11,53),(1093,12,12),(74670,12,43),(80307,14,44),(0x1d005,14,46),(38480,18,43),(0x197489,24,34),(0x21896,24,39),(4287,24,43),(26435,24,45),(0x2689e,24,46),(0x26232,24,47),(0x59942,24,53),(0x2e56e,24,55),(41161,24,56),(7322,25,43),(0x4e66e,26,46),(0x9628d,29,35),(4749,29,45),(0x1d6d6,29,48),(0x4bbfb,29,53),(0x27cb8,31,44),(0xcda8e,31,48),(0x582a2,31,53),(0x7a005,34,39),(0x81f26,34,45),(0x54546,34,50),(0x3ad757,34,53),(0x19e43,35,40),(0x169365,35,51),(50388,35,52),(0x162d24,35,54),(0x2f6b07,35,56),(0x52058,36,53),(9342,38,56),(722,40,43),(8913,40,50),(29803,43,46),(4491,43,51),(42774,43,52),(0x6b2d4,44,46),(0x198718,44,47),(0x77607,44,53),(0x1ded1,44,56),(88893,45,54),(4488,46,50),(0x85345,48,48),(0x217e12,48,55),(0x585c7,48,56),(0x21529,49,53),(22897,50,52),(74843,50,56),(0x971f8,52,53),(0xb314c,52,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(604,![12,-7,16,0,-11,18,-35,1,11,-20,5,40,-25]),(1175,![4,-12,5,0,-9,1,11,19,21,-1,6,-28,-40]),(616,![0,13,-33,0,5,-14,32,10,-20,40,6,-29,14]),(507,![2,19,2,-1,-7,14,-23,9,10,14,12,-7,-40]),(16,![3,-8,21,2,4,6,-22,-7,5,-40,-5,28,-9]),(2609,![28,-5,-1,5,-26,8,22,-6,-20,20,-7,40,-16]),(484,![2,9,-6,0,7,-14,13,-25,-12,9,-16,2,40]),(799,![9,-7,-3,0,-35,5,32,22,-20,40,3,-1,-2]),(378,![40,-5,-12,0,15,-26,17,-4,-9,-10,2,11,-23])]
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
theorem conclusion : AffineWireTree.Solves t2244 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2244

namespace W113Vega13.C08.N2246
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2246
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2246.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,4043,0x201101111000,[.raw 2 0x3f5d57f 6 0x12c02013302]⟩,⟨2,22573,0x102101111000,[.raw 2 0x37dd57f 6 0x12c02013602]⟩,⟨2,40080,0x1001100111200,[.raw 2 0x1f5f57f 8 0x12f020904013202]⟩,⟨2,19865,0x1001102111000,[.raw 2 0x1f5f57f 10 0x12f012e012c06013202]⟩,⟨2,69391,0x101101210000,[.raw 2 0x375ddff 23 0x1300202932d082b032a281f28160a1528120a1002ac11]⟩,⟨2,29827,0x101101211000,[.raw 2 0x375dd7f 11 0x12c02192d012b012a1907]⟩,⟨2,7003,0x201101110000,[.raw 2 0x3f5d5ff 8 0x130020133020304]⟩,⟨2,0x31817,0x101101010021,[.raw 2 0x375ddfd 6 0x13902012d02]⟩,⟨2,237,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,11474,0x101201010011,[.raw 2 0x377ddf5 6 0x13902013102]⟩,⟨2,61242,0x2000100111100,[.raw 2 0x3fdf55f 10 0x12f020133012e012c06]⟩,⟨2,0x33e74,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12f020132020904]⟩,⟨2,65283,0x110012000111,[.raw 2 0x35f7fd5 10 0x13202012f012e012c06]⟩,⟨2,44391,0x110012001111,[.raw 2 0x35f7f55 12 0x1320203040130012f012e06]⟩,⟨2,14615,0x1210010000111,[.raw 2 0x1df7fd5 6 0x13302012c02]⟩,⟨2,20228,0x1001001210001,[.raw 2 0x1f7ddfd 10 0x137020133012c012706]⟩,⟨2,29069,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13602012c02]⟩,⟨2,37842,0x110211000011,[.raw 2 0x35f5ff5 8 0x13402012f020904]⟩,⟨2,0x1a3c9,0x110110201110,[.raw 2 0x35d7f57 10 0x133012c012706013702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2246.length) := [(4146,0,0),(7651,0,1),(7693,0,2),(8338,0,3),(8386,0,4),(8519,0,5),(8365,0,6),(8290,0,7),(8334,0,8),(8374,0,9),(8354,0,10),(8481,0,11),(8434,0,12),(4241,1,1),(8532,1,2),(8345,1,3),(7667,1,4),(8374,1,5),(8308,1,6),(8313,1,7),(8319,1,8),(8295,1,9),(8313,1,10),(8304,1,11),(8359,1,12),(0x12d904,1,34),(4264,2,2),(8325,2,3),(7625,2,4),(8315,2,5),(8327,2,6),(8301,2,7),(8319,2,8),(8275,2,9),(8279,2,10),(8342,2,11),(8419,2,12),(4050,3,3),(8300,3,4),(8122,3,5),(8182,3,6),(8162,3,7),(8126,3,8),(8160,3,9),(8150,3,10),(8109,3,11),(8146,3,12),(0x1c8a3e,3,35),(70736,3,38),(64972,3,40),(0x24e057,3,45),(0xb8093,3,48),(0x304c04,3,53),(0x23ca02,3,56),(4200,4,4),(8348,4,5),(8470,4,6),(8310,4,7),(8366,4,8),(8404,4,9),(8376,4,10),(8467,4,11),(8328,4,12),(3932,5,5),(8339,5,6),(8130,5,7),(8138,5,8),(8054,5,9),(8139,5,10),(8282,5,11),(8062,5,12),(3935,6,6),(8106,6,7),(8062,6,8),(8006,6,9),(7979,6,10),(8030,6,11),(8338,6,12),(4123,7,7),(8224,7,8),(8336,7,9),(8322,7,10),(7933,7,11),(7854,7,12),(4078,8,8),(8242,8,9),(8204,8,10),(7949,8,11),(7988,8,12),(4199,9,9),(8440,9,10),(7747,9,11),(7632,9,12),(0x79cee,9,47),(4198,10,10),(7661,10,11),(7704,10,12),(4202,11,11),(8773,11,12),(0x30c3a7,11,47),(0x132dc4,11,53),(4394,12,12),(0x50228,16,56),(24279,18,43),(0x4c130,18,53),(8376,18,56),(52764,24,29),(99839,24,34),(0x25c02,24,39),(23463,24,43),(73082,24,46),(0x194df,24,47),(0x81300,24,53),(0x4563c,24,55),(83928,25,46),(523,25,54),(54389,26,52),(4465,29,43),(0x5c843,29,45),(0x792c8,29,48),(0x903d7,29,53),(0x51ff4,29,56),(0x2c672,34,39),(44744,34,43),(7441,34,45),(0xc561f,34,47),(0x61eb3,34,50),(0x15b6e4,34,53),(51394,35,40),(0x11c2a3,35,51),(0x71e90,35,52),(0x10f3af,35,54),(48292,36,43),(0x206786,36,48),(0x277b79,36,53),(0x1c0f5,39,39),(0x52010,39,52),(1086,40,43),(16081,42,56),(71966,43,46),(24328,43,47),(24018,43,57),(0x4f9ab,44,47),(0x112133,44,48),(0x9e290,44,55),(0x1a4fe,46,46),(0xf14d0,46,48),(0x120054,47,48),(0x3c345,47,53),(0x2eabb,48,55),(0x6374c,48,57),(0x19f90,51,51),(0x113a43,51,53),(73658,51,56),(0x5540a,52,56),(68491,52,57),(0x10ac75,53,57),(0x10f9ed,56,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(732,![3,1,4,0,0,2,6,-16,-8,-27,-26,32,40]),(75264,![2,3,0,0,-1,2,-3,1,1,0,-1,4,-3]),(2236,![8,33,-20,0,-9,5,12,-10,-23,40,-3,-1,16]),(1175,![40,-1,-13,0,31,-18,-8,-8,0,-3,-18,-11,-7]),(599,![10,5,2,0,-13,-40,40,1,4,-4,14,26,-19])]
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
theorem conclusion : AffineWireTree.Solves t2246 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2246

namespace W113Vega13.C08.N2247
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2247
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2247.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x170c8401b73b8d310,0x110211001011,[.raw 2 0x35f5f75 12 0x13402030401360130012f06]⟩,⟨2,0x2bfb46c13002cc9dc,0x101101210000,[.raw 2 0x375ddff 23 0x1300202932d082b032a281f28160a1528120a1002ac11]⟩,⟨2,0x3a86b75320442445c,0x201101111000,[.raw 2 0x3f5d57f 6 0x12c02013302]⟩,⟨2,0x6b1c967920adabc4c,0x1001100111200,[.raw 2 0x1f5f57f 8 0x12f020904013202]⟩,⟨2,0x5d875dcdcf91e170,0x1001100110200,[.raw 2 0x1f5f5ff 12 0x1360130012f060132020304]⟩,⟨2,0x11b8ba3cb82750792c,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12f020132020904]⟩,⟨2,0x4e1b6c82a906a31e4,0x2000100111100,[.raw 2 0x3fdf55f 10 0x12f020133012e012c06]⟩,⟨2,0x110d5c0f12f0765b10,0x121101010001,[.raw 2 0x375ddfd 15 0x5390538061d021802120a0b012d02]⟩,⟨2,0x1bf290c044baf9854,0x120101011011,[.raw 2 0x37ddd75 29 0x2ac357d34062b01283c210a1f3c160a13321203c21301390136013006]⟩,⟨2,0x9b6833a0aaab99d80,0x10110201110,[.raw 2 0x3dd7f57 10 0x1270201370133012c06]⟩,⟨2,0x8f366a51a01e66568,0x110012000111,[.raw 2 0x35f7fd5 10 0x13202012f012e012c06]⟩,⟨2,0x572a25aabfe3b6d4c,0x110012001111,[.raw 2 0x35f7f55 12 0x1320203040130012f012e06]⟩,⟨2,0x332dbb14a835aeed0,0x110011000211,[.raw 2 0x35f5ff5 8 0x13202012f020904]⟩,⟨2,0x1021c5d8e0cbc73a4,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13602012c02]⟩,⟨2,0x3105437db2bc83e6c,0x1001001210001,[.raw 2 0x1f7ddfd 10 0x137020133012c012706]⟩,⟨2,0x119996de0b1003544,0x1001001211001,[.raw 2 0x1f7dd7d 12 0x13702030401330130012706]⟩,⟨2,0x2516c3c3d14646da4,0x110110200110,[.raw 2 0x35d7fd7 12 0x13301300127060137020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2247.length) := [(0x918963b6bac8128,3,21),(0xd2dd43200861dc078,3,38),(0x76ef1acdfe7a06172,3,43),(0x2b5d6d9c0ffcdf03ec,11,47),(0x2dc0aa697c485512,16,43),(0x2623740a87b68bad0c,16,53),(0x4be180e7de61d69b1c,18,35),(0x28cb6cb7e4c8b9d9e,18,43),(0x6d58d854f1620e514,18,44),(0x1f0db26bd336d9feb4,18,53),(0x12a46429a428a26d48,18,57),(0x50a8dd3c63fae4234,19,53),(0x23f6d25c4a7b14ac,20,43),(0x192222d0f52a20e88,20,48),(0x15d69453039350354c,20,53),(0x17aef1fd6a6850af7c,20,57),(0xe09eb69bf52c6d4a4,23,48),(0xa11bb08c83f0b0a2c,24,29),(0x10a61b59c0ab9ced88,24,34),(0xa716b440033f30544,24,35),(0x4ea0193f3a3929530,24,39),(0x3adc50bfbe462a274,24,43),(0x6daedd7fac5108cb0,24,47),(0xfd01a50f77dccf474,24,48),(0xfadeefa3f7a436e20,24,53),(0x3a0f2db6a2ca33f78,24,55),(0x17aef1fd6a6850af7c,24,57),(0x9c5fc0704c2765b8,25,29),(0x63d32155e81e5b978,25,47),(0x1414af4dd15ffe154,26,29),(0x11785efb2c06235e18,26,34),(0x410c55c75c47fa50,29,43),(0x50278e40b8bacfce7a,29,48),(0x2d846d55758d41392c,29,53),(0x171b942597d3cfc7c0,29,54),(0x108376a525bc8d4ac8,29,56),(0x10e033f14c60d3d886,29,57),(0x1f5213021e05cef208,31,51),(0xf98d5d864e9e82688,31,53),(0x1431b7bea15c54725c,31,56),(0x37d3a3ec90bfc3d20,31,57),(0xcfa80a586df4c67a4,34,39),(0x59f32b55d9a7699d4,34,43),(0x19183b37b7a899d604,34,50),(0x2baced73ee0f586b3c,34,56),(0x4de134329953266e3e,35,46),(0xcdd61619d86cd8c85e,35,51),(0x67f03fe14a1c42808a,35,52),(0x819b8c610c8639ff10,36,53),(0x6b9bf0d344faee1be0,36,57),(0x56f3ba64830a3575a4,39,39),(0x1126a8f5d75e0cace,39,52),(0x7fd0dc78c7be3a08,42,44),(0x1b4841b36f5e679aa,42,48),(0x8f8e6d4426c5364,42,53),(0x1c9a72de4fde322c,43,43),(0x62e9bdb77be7c571d,43,46),(0x20cad82ba72cc5e73,43,47),(0x36ffde64edb3a9126,43,52),(0x6a4778ab28cf3ed00,43,53),(0x389ecebc4337546cd0,44,55),(0x131c2e2cd9a57963c4,45,52),(0x219ac456c36b449df4,46,46),(0x160eac848cfa08e008,46,54),(0x8f0a665512559984c,46,55),(0xbfea64490041ab5b50,47,48),(0xa6b50aead634eac6f6,47,51),(0x368f6d657433e4396a,47,53),(0x219ac456c36b449df4,47,57),(0x4b15fc81c052d0646,50,51),(0x3b7ac74e0e4143b9ba,50,52),(0x267a78cc933612ca5a,51,51)]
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
theorem conclusion : AffineWireTree.Solves t2247 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2247

namespace W113Vega13.C08.N2248
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2248
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2248.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,40294,0x1001102111000,[.raw 2 0x1f5f57f 10 0x12f012e012c06013202]⟩,⟨2,75258,0x1001100111200,[.raw 2 0x1f5f57f 8 0x12f020904013202]⟩,⟨2,54403,0x100102111000,[.raw 2 0x37df57f 8 0x13602012e020204]⟩,⟨2,9907,0x101101211000,[.raw 2 0x375dd7f 11 0x12c02192d012b012a1907]⟩,⟨2,0x2cdc5,0x2000100111100,[.raw 2 0x3fdf55f 8 0x12f02012e020b04]⟩,⟨2,39175,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12f020132020904]⟩,⟨2,26442,0x201101111000,[.raw 2 0x3f5d57f 6 0x12c02013302]⟩,⟨2,0x33214,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,70502,0x2110010000111,[.raw 2 0x35f7fd5 10 0x13302012f012e012c06]⟩,⟨2,14350,0x2110010001111,[.raw 2 0x35f7f55 12 0x1330203040130012f012e06]⟩,⟨2,23357,0x1210010000111,[.raw 2 0x1df7fd5 6 0x13302012c02]⟩,⟨2,83513,0x1210010001111,[.raw 2 0x1df7f55 8 0x133020304013002]⟩,⟨2,85904,0x111211000011,[.raw 2 0x3575ff5 8 0x134020904012f02]⟩,⟨2,83717,0x110211000011,[.raw 2 0x35f5ff5 8 0x13402012f020904]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2248.length) := [(4028,0,0),(7310,0,1),(6961,0,2),(7615,0,3),(7256,0,4),(7045,0,5),(7618,0,6),(7430,0,7),(6922,0,8),(6681,0,9),(7443,0,10),(7965,0,11),(7396,0,12),(3821,1,1),(6975,1,2),(7483,1,3),(7354,1,4),(7292,1,5),(7382,1,6),(0x3ac10,1,7),(7237,1,8),(0x48ddd,1,9),(7449,1,10),(7217,1,11),(7374,1,12),(4136,1,38),(12027,1,39),(17811,1,40),(0x369f51,1,46),(0x2d327f,1,48),(0x198ca6,1,51),(0x37501,1,52),(0x3b902,1,53),(3992,2,2),(7059,2,3),(7274,2,4),(7460,2,5),(7187,2,6),(7081,2,7),(7637,2,8),(7852,2,9),(7096,2,10),(7152,2,11),(7355,2,12),(3747,3,3),(7284,3,4),(7154,3,5),(7487,3,6),(7490,3,7),(7092,3,8),(98464,3,9),(7444,3,10),(7476,3,11),(7324,3,12),(0x45462,3,14),(0x1b44da,3,35),(0x3c065,3,43),(0x25197d,3,46),(0x3a817d,3,48),(0x12c199,3,50),(0x36c8e8,3,51),(0x4f201c,3,53),(3753,4,4),(7476,4,5),(7192,4,6),(7257,4,7),(7524,4,8),(7451,4,9),(7281,4,10),(7273,4,11),(7279,4,12),(3781,5,5),(7045,5,6),(7267,5,7),(7510,5,8),(7592,5,9),(7253,5,10),(7010,5,11),(7200,5,12),(3826,6,6),(7442,6,7),(7106,6,8),(7071,6,9),(7417,6,10),(7599,6,11),(7428,6,12),(3738,7,7),(7160,7,8),(7081,7,9),(7455,7,10),(7447,7,11),(7338,7,12),(0x19af41,7,46),(3831,8,8),(7831,8,9),(7164,8,10),(6899,8,11),(7303,8,12),(4024,9,9),(7120,9,10),(6824,9,11),(7267,9,12),(0x328e9b,9,46),(3720,10,10),(7368,10,11),(7351,10,12),(3868,11,11),(7391,11,12),(0x18b91,11,43),(0x15092e,11,46),(3674,12,12),(0x20ff1,13,46),(0x32a79,14,29),(26475,14,51),(0x991f8,14,54),(6717,16,43),(0x42f33,18,35),(11323,18,43),(0x83aeb,18,54),(0xa2b60,20,53),(0x31c7e,22,24),(15480,24,29),(0x60077,24,39),(48230,24,43),(0x4c3b7,24,45),(0x9aa0f,24,54),(25377,26,46),(0x84aae,29,35),(52471,29,43),(0xb11de,29,48),(0xf693e,29,50),(18394,29,51),(0xe5c1e,29,54),(46013,31,51),(0x8c90f,31,54),(0x2b512e,34,35),(0x13e3b0,34,39),(0x1d4b6,34,43),(0x1c280,34,45),(0x8cfb2,34,50),(0x278da9,34,53),(0x71927,35,46),(0xe758f,39,52),(0x28e40,43,46),(62087,43,51),(25268,43,52),(0x1d633,43,54),(0x248e6,44,46),(0x47a95,46,46),(0x48cd5,46,50),(0x19f17e,47,48),(0x13bf39,47,53),(0x483f6,47,54),(0xf654e,50,52),(0x141c8b,51,51),(0x122603,51,54),(0x2d0d2,52,53),(0x3151d,52,54),(0xf467e,54,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(392,![17,-37,40,-2,-19,-21,22,-14,-2,2,-11,28,7]),(0x1cf3e,![1,0,-1,1,-2,3,1,0,-2,4,-1,2,-1]),(23,![36,16,-34,22,-7,-22,24,16,-27,-40,14,24,4]),(479,![5,8,22,1,3,-18,23,-29,-8,6,-28,25,40]),(66019,![2,-2,0,-1,0,2,0,0,-1,4,-2,1,-1]),(232,![40,-15,-4,-3,-4,0,-9,6,-31,-34,5,30,-5])]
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
theorem conclusion : AffineWireTree.Solves t2248 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2248

namespace W113Vega13.C08.N2250
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2250
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2250.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x2c584,0x2011011000011,[.raw 2 0x3d75ff5 8 0x12e02012f020b04]⟩,⟨2,53712,0x2011011001011,[.raw 2 0x3d75f75 12 0x12e02030401330130012f06]⟩,⟨2,0x3078a,0x2000100111100,[.raw 2 0x3fdf55f 8 0x12f02012e020b04]⟩,⟨2,50982,0x1000200111100,[.raw 2 0x1fff55f 8 0x12f020134020904]⟩,⟨2,0x2831e,0x2110010000111,[.raw 2 0x35f7fd5 10 0x13302012f012e012c06]⟩,⟨2,60313,0x1210010000111,[.raw 2 0x1df7fd5 6 0x13302012c02]⟩,⟨2,67650,0x1010010201111,[.raw 2 0x1df7f55 23 0x2932d082b032a281f28160a1528120a1002ac11013002]⟩,⟨2,61011,0x1001010200110,[.raw 2 0x1f77fd7 33 0x1360203903403c22d132b012a0328142101aa20141e01b41c0a1301aa12079d17]⟩,⟨2,0x1f8be,0x1001010201110,[.raw 2 0x1f77f57 39 0x13602030401963502de343233193002c52f322e042b012a082804a6236e20018c1d0a1203db1b]⟩,⟨2,32305,0x1010010201110,[.raw 2 0x1df7f57 11 0x12d02192c012b012a1907]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2250.length) := [(2631,0,0),(4965,0,1),(3278,0,2),(3472,0,3),(6255,0,4),(4009,0,5),(4180,0,6),(4157,0,7),(4340,0,8),(4381,0,9),(4233,0,10),(4908,0,11),(4820,0,12),(2118,1,1),(4673,1,2),(4651,1,3),(3602,1,4),(5008,1,5),(4765,1,6),(3864,1,7),(4101,1,8),(4118,1,9),(4104,1,10),(4867,1,11),(4811,1,12),(2437,2,2),(4880,2,3),(3593,2,4),(4479,2,5),(4590,2,6),(4839,2,7),(4726,2,8),(4765,2,9),(4787,2,10),(4522,2,11),(4502,2,12),(2440,3,3),(3468,3,4),(4661,3,5),(4618,3,6),(4651,3,7),(4639,3,8),(4628,3,9),(4651,3,10),(4612,3,11),(4644,3,12),(0x73968,3,15),(0x117aed,3,24),(0x8f0e9,3,29),(44038,3,40),(0x3675b,3,41),(55964,3,44),(0x11f70a,3,47),(0x973da,3,49),(0x440683,3,51),(2475,4,4),(4850,4,5),(4733,4,6),(4218,4,7),(4203,4,8),(4300,4,9),(4228,4,10),(4071,4,11),(4043,4,12),(2037,5,5),(4161,5,6),(4373,5,7),(4423,5,8),(4358,5,9),(4374,5,10),(4757,5,11),(4773,5,12),(2103,6,6),(4366,6,7),(4408,6,8),(4345,6,9),(4355,6,10),(4562,6,11),(4580,6,12),(2420,7,7),(4623,7,8),(4596,7,9),(4692,7,10),(3669,7,11),(3747,7,12),(0x46980,7,29),(0x45c3f9,7,34),(0x1bdd1,7,47),(2230,8,8),(4489,8,9),(4545,8,10),(4014,8,11),(4056,8,12),(2226,9,9),(4522,9,10),(3955,9,11),(3985,9,12),(0x303c7e,9,52),(2291,10,10),(3909,10,11),(3949,10,12),(2660,11,11),(5316,11,12),(2657,12,12),(0x63d16d,12,54),(38466,13,29),(0x413ad,13,54),(2930,14,43),(5807,15,43),(0x4ebd2,15,54),(41427,16,43),(0x33ff7,16,51),(28653,16,54),(13832,20,43),(0x2cecf,24,45),(0x2ea54,24,47),(0x81248,24,52),(0x24d36,24,54),(82644,25,29),(73965,27,45),(2511,29,38),(0x320e2,29,45),(0x26eae,29,50),(0x14d9ad,29,52),(0xb10f8,29,54),(0x6eeda,31,44),(0x163182,31,45),(0x29c6e,32,45),(0x2399a,32,46),(0x979e2,32,52),(46969,34,38),(10464,34,40),(0x19b5bf,34,47),(68174,34,50),(32669,34,52),(0x1fcaa5,34,54),(32462,35,40),(44820,36,38),(40068,36,43),(8191,38,46),(1335,38,52),(0xfb853,39,45),(60395,39,47),(0xdf681,39,48),(1929,40,43),(12698,40,47),(1946,41,43),(2407,43,43),(0x25040,43,46),(0x2dbe7f,44,46),(0x69def,44,52),(0x9a160,44,53),(0x32e252,45,46),(0x3269b,45,48),(31394,45,53),(0x9c746,45,54),(0x20b2ab,46,46),(0x12645d,46,49),(0x245b1f,46,50),(0x5fd06,47,49),(0x59c24,47,51),(21439,47,54),(0x3e4b9,48,53),(0x14d5f0,49,52),(0x83234,51,51),(0x26941a,51,52),(0x53848,51,54),(0x174a99,52,53),(0x1448be,54,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(637,![15,23,-7,0,-4,10,5,-27,-14,-15,-18,40,39]),(380,![32,-34,7,0,-40,30,18,-9,-8,-6,-7,-10,-9]),(0x3b494,![0,1,-1,0,0,-1,2,0,4,1,-4,-3,1])]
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
theorem conclusion : AffineWireTree.Solves t2250 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2250

namespace W113Vega13.C08.N2253
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2253
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2253.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0x1bebe5a7b85c13b088,0x1001102111000,[.raw 2 0x1f5f57f 10 0x12f012e012c06013202]⟩,⟨2,0x37c0c913b519ef6578,0x1001100111200,[.raw 2 0x1f5f57f 8 0x12f020904013202]⟩,⟨2,0x105d52b94872064160,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12f020132020904]⟩,⟨2,0x2d74d90b8688e0920,0x1000100121100,[.raw 2 0x1fdf75f 28 0x12f022d384b371432012b192714210a1f1c1d0a1b1416280d01aa17]⟩,⟨2,0x3c4015f6a1f380c32c,0x2000100111100,[.raw 2 0x3fdf55f 8 0x12f02012e020b04]⟩,⟨2,0x3e0c6d1b0ef0f6b4b8,0x2100100111100,[.raw 2 0x37df55f 8 0x12f020b04012e02]⟩,⟨2,0x36b45a177bb819794c,0x1000200111100,[.raw 2 0x1fff55f 23 0x12f02053805350534052e052c021f041d021b02100f13]⟩,⟨2,0x735b4d87610e642dc,0x1000100211100,[.raw 2 0x1fdfd5f 21 0x12f0205370f340530052c1423021d0616020e1411]⟩,⟨2,0x961dcaddffc04ecee8,0x1210010000111,[.raw 2 0x1df7fd5 6 0x13302012c02]⟩,⟨2,0x26762cf01a2505af1c,0x2110010000111,[.raw 2 0x35f7fd5 10 0x13302012f012e012c06]⟩,⟨2,0x80f343a239fba2fc10,0x1001102110000,[.raw 2 0x1f5f5ff 12 0x130012f012e060132020304]⟩,⟨2,0x8bdda47c14130a28,0x1010010201111,[.raw 2 0x1df7f55 23 0x2932d082b032a281f28160a1528120a1002ac11013002]⟩,⟨2,0x287f112243fb75e208,0x101101210000,[.raw 2 0x375ddff 23 0x1300202932d082b032a281f28160a1528120a1002ac11]⟩,⟨2,0x38247868a072271f98,0x110012000111,[.raw 2 0x35f7fd5 10 0x13202012f012e012c06]⟩,⟨2,0x168592ad8ea16f75c8,0x110012001111,[.raw 2 0x35f7f55 12 0x1320203040130012f012e06]⟩,⟨2,0x666f7d92363f5549a0,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0x6ea924bb6f0da03eb8,0x1001010100112,[.raw 2 0x1f777d7 8 0x135020104013602]⟩,⟨2,0x129bd99e5d91c46580,0x1001010200101,[.raw 2 0x1f77fdd 12 0x1350201360130012d020108]⟩,⟨2,0x631d133d9526603508,0x1010010201110,[.raw 2 0x1df7f57 11 0x12d02192c012b012a1907]⟩,⟨2,0x884c59a01a1f423de,0x1001020111000,[.raw 2 0x1f7f57f 17 0x1380205341e321e2f01290a1f0c1b3c0d]⟩,⟨2,0xba909a534b1e101b72,0x1001010121000,[.raw 2 0x1f7777f 23 0x1380219331e321e2f012a14210a20161d0a190a185013]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2253.length) := [(0x4ef907e75f757b1d6a0,1,13),(0x1553369ee3ddaed3d8,1,14),(0x2b5f8ab00672f968de8,1,17),(0x1786eb5f2c46a2fa04,1,38),(0x166d020e99abd865f0,1,42),(0x5270f657d5a4b5cd80,3,40),(0x219d470a7739dc978c,3,43),(0x677cd59250494b5c8,14,14),(0x1768fa1d850aa60d958,14,35),(0xb144027b3368825bcc,14,45),(0x10e5768bf04d85e1148,14,51),(0x720e7df6a9fa795b5a,14,56),(0x3e98754e3edb510c08,16,16),(0x12ed286eaf489e0558,16,43),(0x2a175e03e02c9dc13c,16,47),(0x4110a0cf13c1969a10,18,35),(0xa947c6b2e533abd14,18,43),(0x6463db3075733a52c,18,51),(0x38a908bdd73ca82148,18,52),(0x5d5810f3edc3311238,18,55),(0x2f0dd6be588d45f408,19,19),(0x32a91688201c0ec4080,19,47),(0x4486c27a0fb6130d8,20,25),(0xbba18502c664ee2360,20,39),(0x195aa3f91ccff8453c,20,43),(0x485f880502e1c65d248,20,45),(0x103ca34479c94e60962,20,48),(0x88d4fc23b93d32cec6,20,50),(0x4bd68494df86609644,20,52),(0xf95175c27aca97bd82,20,55),(0x2c133e8b443e69e920,21,29),(0x23e33cefdcc316a926,21,56),(0xebde81ad8ff76a3818,22,46),(0xaa2a489b5a9d7749c,22,52),(0x2511632e56fda7c1304,24,45),(0xe33238118e1e804bc8,25,46),(0x305d9bb6e783d16668,25,47),(0xc3a7c6d985bd7e88b8,25,53),(0x10f6d8d0d699ee95672,25,56),(0x22e357610b6563e03c,26,51),(0x225a7d9cc907a05a48,26,56),(0x87b5e564b31a4c15f8,27,48),(0x1585a40c34dc735c538,28,48),(0x76b9d06f2fe69ba480,29,29),(0x376050b1166f7c08e8,29,30),(0x4486c27a0fb6130d8,29,32),(0x37799910d5bdf464ae0,29,35),(0x5ec3b706b2e318f65c,29,39),(0x2ebc41bbbbd418518,29,43),(0xc87993ca1eca5955f4,29,46),(0x645bf0da4af2f41b04,30,47),(0x127dfd6938c32f8454,30,48),(0x1f03922bca31e70ac8,30,53),(0x68fdb03b4c6af50222,30,56),(0x25bb8d76f25845387a0,31,52),(0x4638d8be925acf4790,34,43),(0xba13ad5abefd38c3e,38,56),(0x1a819f134c87970bf9a,39,39),(0x2795a85b01f29f2c1d,40,56),(0x31211301fea862dfd,41,56),(0x2d016ef77c663889ee,42,48),(0x2a585beb9d05edd76e,42,53),(0x2bae96d41355980301,42,56),(0x21430a8621f6b493c8,43,46),(0x2de8778665840412a0,43,52),(0x1e4221bb6e776c3e78,43,54),(0x5b245ab3ae73785e83,43,56),(0xaf8c4c87b4ea16670a,46,46),(0x799dcfaee081c1302a,51,51),(0x135aa0299447948920e,53,55)]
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
theorem conclusion : AffineWireTree.Solves t2253 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2253

namespace W113Vega13.C08.N2259
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2259
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2259.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 26 → CachedRows.Data := ![⟨2,0x39c0b5ed6cb783bcb8e00,0x201101110000,[.raw 2 0x3f5d5ff 8 0x130020133020304]⟩,⟨2,0x39d76ce02b75501cbe1c0,0x101102111000,[.raw 2 0x375f57f 10 0x12c02013c0138012e06]⟩,⟨2,0x497c463666436c991dd98,0x101101210000,[.raw 2 0x375ddff 23 0x1300202932d082b032a281f28160a1528120a1002ac11]⟩,⟨2,0x2519296334e9e5333f848,0x110011000211,[.raw 2 0x35f5ff5 8 0x13202012f020904]⟩,⟨2,0x13566053301f7a21a48208,0x110011001211,[.raw 2 0x35f5f75 10 0x132020304013a020904]⟩,⟨2,0xafa514e9085b48daf4478,0x1001102110000,[.raw 2 0x1f5f5ff 12 0x13a012e012c060132020304]⟩,⟨2,0xce208c2ca095ea73a1888,0x1210010000111,[.raw 2 0x1df7fd5 6 0x13302012c02]⟩,⟨2,0x8321e0a94c7fff02342e0,0x2110010000111,[.raw 2 0x35f7fd5 10 0x13302012f012e012c06]⟩,⟨2,0x18e13fdf4c4f5782af670,0x101201010011,[.raw 2 0x377ddf5 6 0x13b02013102]⟩,⟨2,0x1423e90a42b92b0f101ce0,0x101101010021,[.raw 2 0x375ddfd 6 0x13b02012d02]⟩,⟨2,0xc29ed0540e888de1a4f10,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0x6b790f06e5f6d19427c80,0x110012000111,[.raw 2 0x35f7fd5 10 0x13202012f012e012c06]⟩,⟨2,0x4ebb806073f6edae96928,0x110012001111,[.raw 2 0x35f7f55 12 0x132020304013a012e012c06]⟩,⟨2,0x51d22d7dcd05458a02ca8,0x2000100111100,[.raw 2 0x3fdf55f 10 0x12f020133012e012c06]⟩,⟨2,0x2938dd01467e131a3e5f8,0x1000100120100,[.raw 2 0x1fdf7df 33 0x13a02193c01fa3901af371934062b0128501f0a1a0a184614460d01fa03039019]⟩,⟨2,0x1042b414ab09f9acc37910,0x1000100121100,[.raw 2 0x1fdf75f 21 0x12f0214391437012b0f27021e081b0214100d3c11]⟩,⟨2,0xadfd928807eb2b9350d48,0x1000100110200,[.raw 2 0x1fdf5ff 10 0x13a0201320209020306]⟩,⟨2,0x3e3f1034ed473e9849340,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12f020132020904]⟩,⟨2,0x1fe374255b705c66123b0,0x100102111100,[.raw 2 0x37df55f 10 0x13c0138012c06012e02]⟩,⟨2,0x10119ecabb78da53b7588,0x2100100111100,[.raw 2 0x37df55f 10 0x133012f012c06012e02]⟩,⟨2,0xb3934fc17c113b3e4e9a8,0x110101020011,[.raw 2 0x35ddff5 17 0x1e3d01293c240a210c1d550b013c020904]⟩,⟨2,0x5667febad5754eb545f30,0x121001010011,[.raw 2 0x377ddf5 8 0x13d020904013102]⟩,⟨2,0x12e3230b3e58abb60699c0,0x1020110101100,[.raw 2 0x1fd775f 8 0x13102013d020904]⟩,⟨2,0x452e41d6d5fb8721d4c78,0x1001010100112,[.raw 2 0x1f777d7 8 0x135020104013602]⟩,⟨2,0x137b202edfefd8e8ba7cf0,0x1001001211001,[.raw 2 0x1f7dd7d 20 0x13d0135012f012e012c02030c01330130012706]⟩,⟨2,0x847ab6b7305d3e0776260,0x110001020011,[.raw 2 0x35fdff5 24 0x13d02012a0229032614210a1f1e1a66180a140a12029813]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2259.length) := [(0x1211ec3ef7c0e4be68a678,3,40),(0x411efa406601bacc864c8a,13,61),(0x408dfd32dd8eb01375610,14,14),(0x6b45181dba6c5c633186d0,16,34),(0x2d25a860925c9e31e7740,16,43),(0x1f688b67d68e98fb45e588,16,45),(0x2ede418f06dc909db65118,16,47),(0x23aefa7828600a1bff07d8,16,58),(0x13802ea1b08ffe9f5720a0,16,60),(0x4f11b3cf8a01dfeb2ac2,16,61),(0x113a02e69687c95ee06148,17,47),(0x5ca9c4a84086aaecb5f50,17,53),(0x3b48c2a6d1dfe698539260,17,59),(0x1dc517a27794a12353350,17,60),(0x7bb0f84818e6de97b9d10,18,18),(0xcb35ced1542e30369e90,18,25),(0x22c1efca8e8cef9d9ba130,18,53),(0x21c18c890babb57f35d650,18,60),(0xa344514d7f0e614827e30a,18,61),(0xd8f383a8a6a39dd1e4220,20,34),(0x5170ff6b0e2adc38140fd0,20,55),(0x324c3078d28275106506d8,22,46),(0x1739e102664e11580dcee0,22,53),(0x377cb16bac8b3eb4139d8,23,46),(0x342d53820cb9dff1c33010,23,48),(0x15abb2ed21f59de50ffbd0,23,55),(0x2bd252f5ac2dbadc5d8be,24,43),(0x194f820149e0ee17b44198,24,58),(0x2134323f200f3457d97e30,25,46),(0x2c19e9bc5d9e36b8c7e260,25,53),(0x7c663f5c7d8cb58d6d030,25,59),(0x1dfba4b3d7ab8f1ba4ea8,27,46),(0x4e927e21b7b57b9e3af72a,27,61),(0x6537231179c869e35901e0,29,39),(0x1605b6c5bb7fb36cbfe6a,29,43),(0x3b5046a694abbd594788d8,29,48),(0x5da85746359777dbacee0,29,52),(0x31caa92131fbcca67a7878,29,61),(0xc8908e83a690223b6f680,31,31),(0xecc4f4f2d82e91136e80,31,38),(0x42b1bd46dcbfc30434c90,31,46),(0x101dc3790262ffcc7e7778,31,54),(0x1da3483dc7a16552a5ce88,32,48),(0x350482138e6b352ef3a58,32,52),(0x120be3c4fbad1b5e84da80,33,55),(0x30db73bc8ecb5265d14a4,38,53),(0x2c33598d90db69c146a130,39,39),(0x8f7ca6837bf9123d7f8,39,40),(0x30e88866cc9e9d397dba0,39,49),(0x1188ad4c648b18e09448,40,43),(0x3d2d08f80685615d6b57,40,61),(0x2f3692f68c752485973e8,42,44),(0x14d46ac21fba1130d6200,42,55),(0x6f6e9fb55e2c5696a5f0,43,43),(0xa0afba40446365c1c0ef8,43,44),(0xc65c4332722cb01538200,43,46),(0x55b36bd047ad834cd85a4,43,52),(0x34345dd9c551e4447e498,43,55),(0x5f69679850273a855f1d1,43,60),(0x38160956eecb851f910160,46,46),(0x5194501f03c6cefce95030,48,58),(0x4ca8ed09da81c3e4e964d4,51,51),(0x342c35e43dce363acff958,51,60),(0x30efec4115d7d45a70f057,51,61),(0x44c40ee92ccfb0d63fdfe8,52,52),(0x3b534346f72edaef1535e3,59,61)]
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
theorem conclusion : AffineWireTree.Solves t2259 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2259

namespace W113Vega13.C08.N2260
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2260
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2260.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x821a988,0x2110010000111,[.raw 2 0x35f7fd5 10 0x13302012f012e012c06]⟩,⟨2,0x25ced54,0x2110010001111,[.raw 2 0x35f7f55 12 0x133020304013a012e012c06]⟩,⟨2,0x2116f96,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12f020132020904]⟩,⟨2,0x795761d,0x1001102110000,[.raw 2 0x1f5f5ff 12 0x13a012e012c060132020304]⟩,⟨2,0x1c094df,0x1001102111000,[.raw 2 0x1f5f57f 10 0x12f012e012c06013202]⟩,⟨2,0x1ed8699,0x2001101110000,[.raw 2 0x3f5d5ff 12 0x13a012e012c060133020304]⟩,⟨2,0x167415,0x1001100110200,[.raw 2 0x1f5f5ff 10 0x13a0209040132020304]⟩,⟨2,0x1f23581,0x1001100111200,[.raw 2 0x1f5f57f 10 0x13d013a013906013202]⟩,⟨2,0x22a1453,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0x2ec039c,0x1001210101100,[.raw 2 0x1f7775f 10 0x13d02013a0139013406]⟩,⟨2,0x3ea7fb2,0x1010010101120,[.raw 2 0x1df775f 6 0x12d02013b02]⟩,⟨2,0x2ecfa39,0x1010010201110,[.raw 2 0x1df7f57 11 0x12d02192c012b012a1907]⟩,⟨2,0x9482a13,0x1001010121100,[.raw 2 0x1f7775f 12 0x13c020904013a0139013406]⟩,⟨2,0x321bd5b,0x110101020011,[.raw 2 0x35ddff5 12 0x13a0139013406013c020904]⟩,⟨2,0x2ab74f2,0x101201010011,[.raw 2 0x377ddf5 6 0x13b02013102]⟩,⟨2,0x654765e,0x101101010021,[.raw 2 0x375ddfd 6 0x13b02012d02]⟩,⟨2,0x6723ca,0x1001010111200,[.raw 2 0x1f7757f 8 0x13c020904013802]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2260.length) := [(0x59310,0,0),(0xb1c2f,0,1),(0xb1683,0,2),(0xb193e,0,3),(0xb209e,0,4),(0xb1b1d,0,5),(0xb13ea,0,6),(0xb14dc,0,7),(0xb1031,0,8),(0xb162f,0,9),(0xb1825,0,10),(0xb1f40,0,11),(0xb1aee,0,12),(0x58cf9,1,1),(0xb1942,1,2),(0xb19e0,1,3),(0xb1ae3,1,4),(0xb18a1,1,5),(0xb1601,1,6),(0xb1b39,1,7),(0xb1689,1,8),(0xb1a90,1,9),(0xb1b52,1,10),(0xb1c03,1,11),(0xb1959,1,12),(0xb381fee7,1,46),(0x58e4d,2,2),(0xb19c8,2,3),(0xb18a3,2,4),(0xb161a,2,5),(0xb1a3f,2,6),(0xb1cb3,2,7),(0xb1a50,2,8),(0xb1c0c,2,9),(0xb1b0c,2,10),(0xb192d,2,11),(0xb18c9,2,12),(0x58d0c,3,3),(0xb192c,3,4),(0xb1a1f,3,5),(0xdd6974a0,3,6),(0xb1a1a,3,7),(0xb1a0f,3,8),(0xb1a0d,3,9),(0xb1a0a,3,10),(0xb1a0b,3,11),(0xb1a24,3,12),(0x8774e17,3,23),(0xad045b4,3,32),(0x245b308b,3,50),(0x9cf81f2,3,52),(0x54bc658c,3,55),(0x462af1,3,58),(0x59184,4,4),(0xb1641,4,5),(0xb15d0,4,6),(0xb16fa,4,7),(0xb15bd,4,8),(0xb135f,4,9),(0xb18d1,4,10),(0xb1e52,4,11),(0xb1718,4,12),(0x59247,5,5),(0xb174f,5,6),(0xb138d,5,7),(0xb1c11,5,8),(0xb1c5e,5,9),(0xb188b,5,10),(0xb19ee,5,11),(0xb1ce7,5,12),(0x58e1b,6,6),(0xb1f54,6,7),(0xb2035,6,8),(0xb1c65,6,9),(0xb1bed,6,10),(0xb134c,6,11),(0xb17de,6,12),(0x590eb,7,7),(0xb1971,7,8),(0xb19ad,7,9),(0xb1cb9,7,10),(0xb166e,7,11),(0xb1896,7,12),(0x5938b,8,8),(0xb1b9e,8,9),(0xb178b,8,10),(0xb12f0,8,11),(0xb1a09,8,12),(0x59077,9,9),(0xb16ce,9,10),(0xb174f,9,11),(0xb1e77,9,12),(0x7990622a,9,55),(0x7429509,9,60),(0x58e89,10,10),(0xb1aed,10,11),(0xb1811,10,12),(0x5912e,11,11),(0xb1998,11,12),(0x3137dc6,11,43),(0x58e6a,12,12),(0x1534677,12,43),(0x20eb1145,16,35),(0x583bd4,16,43),(0x12dc9ec3,17,60),(0xcc37cf1,18,60),(0xa6b015,20,60),(0xfc43019,21,55),(0xc265fee,21,60),(0x1ba604d2,24,35),(0xc2164ad,24,60),(0xd299f2f,25,44),(0x1dc70bd3,25,47),(0x3dc7ec9,28,60),(0x278a47b3,29,35),(0x3d41547,29,52),(0x440df75,29,60),(0x51c4d4c,34,58),(0x1d8af5a5,35,46),(0x253947a5,35,51),(0x5bc6e858,36,44),(0x2aacec83,36,47),(0x197f9cff,36,59),(0x441b5e6,39,47),(0x65a5d7f,39,48),(0x57db083,39,58),(0x3146c,40,43),(0x9c6f2,43,43),(0x324c1c9,43,44),(0x1a8ce92,43,46),(0x14406c31,44,52),(0x251d668d,44,55),(0x1b428a24,45,61),(0x44ae615d,46,53),(0x3e8e4689,46,55),(0x3d9cb50d,46,59),(0x41ce76c6,47,55),(0x444be894,48,59),(0x71390f,52,61),(0x3cc9449c,53,55),(0xb85c700,53,60),(0x761e6ec,54,59),(0x87db9a6,55,56),(0x13e9b93c,55,59),(0x461b068,55,61),(0x288b4231,58,59),(0x98eaa71,58,61),(0x53443b6a,60,61)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(8949,![14,-40,-31,0,-8,14,-38,15,15,11,32,-28,-24]),(0x1069c46,![1,2,0,0,2,0,0,-3,-4,0,-1,4,4]),(0x84ac01,![4,-3,-2,0,3,-2,0,-1,1,0,-2,-2,1]),(0x1d15b2,![25,15,-9,0,4,-19,-6,34,-40,-1,18,-10,-8]),(81711,![12,0,14,0,-12,9,-5,-22,-22,40,-15,-1,20]),(0x15c658,![0,11,20,0,3,-1,-8,-8,-9,-16,-7,40,-4]),(20115,![18,-1,6,0,-5,-25,-1,28,-40,2,21,-3,-8]),(0x8af02,![32,12,-17,0,0,40,-27,-38,-22,23,-20,18,30]),(0x95498,![0,8,10,0,26,-3,-24,-13,-21,-34,24,40,-29]),(0xde195,![18,-18,-13,0,40,-12,4,-22,27,-12,-23,-12,-7]),(0x194db18,![2,0,-2,0,1,0,0,-2,-1,4,-1,-3,3]),(0x17fd69,![15,4,-16,0,9,3,4,-23,-15,40,-15,-28,32]),(0x7e8e4a,![2,-3,-3,0,-1,4,-2,-1,1,-1,2,-1,-1]),(0x333c5,![21,-25,-31,0,-6,40,-19,-11,8,-12,19,-12,-13]),(0x223a111,![4,1,-1,0,3,-1,-2,-1,-4,-2,0,3,0]),(52031,![40,12,-8,0,34,-12,-18,-10,-37,-23,-3,33,1])]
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
theorem conclusion : AffineWireTree.Solves t2260 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2260

namespace W113Vega13.C08.N2262
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2262
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2262.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 23 → CachedRows.Data := ![⟨2,0x2b5bad570cadef14f613c,0x1001100110200,[.raw 2 0x1f5f5ff 10 0x13a0209040132020304]⟩,⟨2,0x12056eb6f83bf989019c,0x1001010110002,[.raw 2 0x1f775ff 29 0x373d2835142f3c2e192c032b14270a241e2204170a0369170138020304]⟩,⟨2,0x2dc76dfd10a8343da19fc,0x1001010111002,[.raw 2 0x1f7757f 28 0x373d2835142f3c2e192c032b14270a241e22041701dc036917013802]⟩,⟨2,0x230dbef37c098d5c167f4,0x1001102110000,[.raw 2 0x1f5f5ff 12 0x13a012e012c060132020304]⟩,⟨2,0x4a19d3546934267ef1b8,0x2001101111000,[.raw 2 0x3f5d57f 10 0x12f012e012c06013302]⟩,⟨2,0x4fbe400608ddbd39340b8,0x2000100111100,[.raw 2 0x3fdf55f 10 0x12f020133012e012c06]⟩,⟨2,0x1ccf4fbc9baaf6844be38,0x1000200110100,[.raw 2 0x1fff5df 25 0x13a021e3d1e3c0539192e192c012b181f02170c1432033c15]⟩,⟨2,0x27cdabc5cc5496bac7adc,0x1000100120100,[.raw 2 0x1fdf7df 33 0x13a024b3d02c5394b37322e192d022b02284b275a1f0a1a0a193218280d02f71b]⟩,⟨2,0xcaae447353de842ff368,0x1000100121100,[.raw 2 0x1fdf75f 21 0x12f0214391437012b0f27021e081b0214100d3c11]⟩,⟨2,0x781a44e2878c6bd021da4,0x1001010210001,[.raw 2 0x1f77dfd 31 0x373d2835142f3c2e192c032b14270a241e2204170a0369170138012d012c06]⟩,⟨2,0x275e461ea278dbcd68b4c,0x110012000111,[.raw 2 0x35f7fd5 10 0x13202012f012e012c06]⟩,⟨2,0x18362673254d8710981c4,0x110012001111,[.raw 2 0x35f7f55 12 0x132020304013a012e012c06]⟩,⟨2,0x448fbbfab04d45d5cd84,0x110011000211,[.raw 2 0x35f5ff5 8 0x13202012f020904]⟩,⟨2,0x1bf375bf73d44397d502c,0x2110010000111,[.raw 2 0x35f7fd5 10 0x13302012f012e012c06]⟩,⟨2,0x3901bdf83f2f0b1ca94e4,0x1210010000111,[.raw 2 0x1df7fd5 6 0x13302012c02]⟩,⟨2,0xcc35a93b90039b91ac74,0x100102111100,[.raw 2 0x37df55f 10 0x132012f012c06012e02]⟩,⟨2,0x3bbac9c24a98c6661008,0x2011011000011,[.raw 2 0x3d75ff5 10 0x12e020133012f012c06]⟩,⟨2,0x12943ba2de0e78091bec0,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0x4b64d3efa978ee2ff4c00,0x121101010001,[.raw 2 0x375ddfd 11 0x193c012b01261907012d02]⟩,⟨2,0x82412c806462f037d098,0x110101011002,[.raw 2 0x35ddd7f 8 0x136020135020104]⟩,⟨2,0x1c932474aa5ef070350f4,0x1001010100112,[.raw 2 0x1f777d7 8 0x135020104013602]⟩,⟨2,0x11ff66e32a984078e2398,0x1010010101120,[.raw 2 0x1df775f 6 0x12d02013b02]⟩,⟨2,0x180c25f9e99ef0c93b6d8,0x110101001112,[.raw 2 0x35ddf57 29 0x138020304373d2835142f3c2e192c032b14270a241e2204170a036917]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2262.length) := [(0x5ff89ee703b7027542980,3,40),(0x1470c5db6659fec59c90,3,41),(0x71b3704c82ed910a8780,3,42),(0x5d0565eac3bb966ed66f0,3,43),(0xd05974a40520072f9faf8,13,35),(0x83696af90d6027c8b3070,13,45),(0x7b700d59d6d243814a40,16,45),(0xac6f2b0838e9490b75dbc,17,47),(0xade2f08fe44426204736c,17,58),(0xacde3b46a5903d782e31c,17,59),(0x1331530df0b5b75ca5de30,18,45),(0x1fb2c51d48554529adde8,18,46),(0x168a0a65bd4c8c10193f0,18,55),(0x82d52199225dc8b6d0324,18,61),(0x7bdfa7bf8883fd1df4684,19,45),(0x5f28a9df9a395e64e5cfc,19,57),(0x6abdd17a82dd04dd65ac0,19,59),(0x7d6830873a2cc2dd4aae8,19,61),(0x3998ae5ae58c8d66acaf8,20,35),(0xf2aef17d1b4f1a347c924,21,61),(0x32b4357cb7fb30242a558,22,46),(0x151ac6bdd8fe668acae78,22,55),(0x8abc131b078073db1bc0,23,46),(0xed39e7408b3b737b07238,24,35),(0x47cd1d998be192ecdaf8,24,43),(0x2f7767f6a02f791c42774,24,58),(0x12b88efb45e2038cba808,24,60),(0xf67f1e37c60256d48eb9c,25,46),(0x90a6abb2834d373d323b8,25,47),(0x1366fca00a360ebe816130,25,60),(0x6ce897eef5b4e6a6e9408,26,35),(0x370524b7f7777ec2e89e0,28,55),(0xf859d1f0a03a367cdef74,29,48),(0xde0da155368488466126c,29,60),(0x9b9fa296ca9c696787ecc,30,58),(0x3c3c48b1ce2e22a368f94,30,61),(0x228f9204b0db4b5f4291c,31,46),(0xf025b93fe44743230e2d0,31,52),(0x9163347b7f3c612ef61b8,32,47),(0x99728a028adc8fc88ea0,32,58),(0x6abdd17a82dd04dd65ac0,32,59),(0x36c3d47b29429b8fe1218,33,51),(0x71ea5687aa5a6dbd49f38,35,61),(0x1b5fc31fe4622a6727e1c,38,45),(0x28e5e4739b4d67ada0f0,38,47),(0x43aa47a247e39d8ee935c,38,60),(0x23c472112b9a2ec31eed58,39,39),(0x60bfdd8aaeb7fc7fa585,39,43),(0x6b821438283f4a5e1d3,40,43),(0x17785b7abb50360d4fa92,40,55),(0x67a26cf3b1767bcccb72,41,45),(0x2802cad1aed7daeb488b4,41,47),(0xcdb83a35139ba3351630,41,60),(0x9d543bb22ebb358523f8,42,45),(0x16bafda5c63e1e3ba59d8,42,46),(0x12fc406ff7efac9b57b22,42,55),(0x22bfe946429b6cce2597,43,43),(0x185dcb90260e0c2957b6c,43,44),(0x5222008177f2ad46a48db,43,46),(0x5351986a63e5cedc9465f,43,47),(0x47ce4c67466c93a91ca7,43,49),(0x2350059e186b79df70cb2,43,52),(0xbcec91ce77c9907db703,43,53),(0x5ccdb4158f9bb519cb6ea,43,60),(0x4fe1ab879826f4bb0c417,43,61),(0x51f99fbcc738ad37aa5f0,50,51),(0x1a6bb87c400693c526647a,51,51),(0x91c2a838c0fbb9d5ef84a,53,53),(0x1038cfeb3e88b05056c964,57,57)]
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
theorem conclusion : AffineWireTree.Solves t2262 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2262

namespace W113Vega13.C08.N2264
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2264
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2264.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 27 → CachedRows.Data := ![⟨2,0x6606deec19e6ce428cf9e4,0x1101001010021,[.raw 2 0x177ddfd 6 0x13e02012702]⟩,⟨2,0x13ecddb8f7bf24deb89d76,0x2000100111100,[.raw 2 0x3fdf55f 19 0x12f02013e013c01370233022e01250403040f]⟩,⟨2,0x238edf4b9f4ae20cdbe510,0x1000200111100,[.raw 2 0x1fff55f 19 0x12f020f3c05370a34021f04180216020d140f]⟩,⟨2,0x2ec8bddaff27049018da1c,0x1000100110200,[.raw 2 0x1fdf5ff 10 0x13a0201320209020306]⟩,⟨2,0x45af239bd3d48228623de,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12f020132020904]⟩,⟨2,0x25bdd74b83ca491ded1362,0x1000100121100,[.raw 2 0x1fdf75f 21 0x12f0214391437012b0f27021e081b0214100d3c11]⟩,⟨2,0x4ac06e65a7f98a0663a90,0x101201010011,[.raw 2 0x377ddf5 6 0x13b02013102]⟩,⟨2,0x4245948255633cae2264a,0x1001102111000,[.raw 2 0x1f5f57f 10 0x12f012e012c06013202]⟩,⟨2,0x16b249f3f6139cbd449ed0,0x1001102110000,[.raw 2 0x1f5f5ff 12 0x13a012e012c060132020304]⟩,⟨2,0x97e6dfa2976b4a16373ca,0x2110010000111,[.raw 2 0x35f7fd5 10 0x13302012f012e012c06]⟩,⟨2,0x27d7980cbbdad248fe632a,0x1210010000111,[.raw 2 0x1df7fd5 6 0x13302012c02]⟩,⟨2,0x34d980289cc635b42912c,0x1110010000211,[.raw 2 0x15f7ff5 12 0x13302013d0137012f020908]⟩,⟨2,0x10912c8e7477d45a9d99f6,0x121101010001,[.raw 2 0x375ddfd 11 0x193c012b01261907012d02]⟩,⟨2,0xe68ddb447b2e975e005c6,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0x30172a1be4fc1ef4ab52f8,0x110011000211,[.raw 2 0x35f5ff5 8 0x13202012f020904]⟩,⟨2,0xc6396b78437c850daed4a,0x110012000111,[.raw 2 0x35f7fd5 10 0x13202012f012e012c06]⟩,⟨2,0x3ef1afeb2f444f44fc210,0x1110010000112,[.raw 2 0x15f7fd7 28 0x13302323d2835142f3c2e01822c032b14270a241e2204170a036917]⟩,⟨2,0x77b8b7ce0d915b858c10,0x2011011000011,[.raw 2 0x3d75ff5 10 0x12e020133012f012c06]⟩,⟨2,0xca27cd76bc4a7af5364cc,0x1101001210001,[.raw 2 0x177ddfd 19 0x33e013a02360235012c01250423040f012702]⟩,⟨2,0x29f92a2ad785fa2e89864c,0x110101011002,[.raw 2 0x35ddd7f 10 0x13602013b0135012d06]⟩,⟨2,0x22a3e500f485bec7cc23cc,0x1101001010012,[.raw 2 0x177ddf7 10 0x13e0201360135012706]⟩,⟨2,0x1f01b04771f67a771230,0x1000110120100,[.raw 2 0x1fd77df 25 0x643a193732341933192d012b01260a1f0a191e187d15013902]⟩,⟨2,0x1c79a9e24e707b5142694c,0x1010010201110,[.raw 2 0x1df7f57 11 0x12d02192c012b012a1907]⟩,⟨2,0x23226a7c8f63e067216620,0x1101211001,[.raw 2 0x3f5dd7d 32 0x323d2835142f3c2e01822c032b14270a241e2204170a03691701330130012d06]⟩,⟨2,0x1793590b08ebf5b9c809e4,0x1010010200111,[.raw 2 0x1df7fd5 11 0x192d012b012a1907012c02]⟩,⟨2,0xca271346501e7fb87c74e,0x10110201110,[.raw 2 0x3dd7f57 19 0x12702033e013a02360235012c01250423040f]⟩,⟨2,0x8dfc92201d936f2f175a2,0x110101210000,[.raw 2 0x35dddff 20 0x13c013a01370136012d0a013b0135012d020308]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2264.length) := [(0x2b56d5f841b55bd1c08a7c,3,40),(0x308ad401381708b98872ea,13,46),(0x4ea8ca15a0d737304505e,14,43),(0x4a39cfbcc8cee9a3a9a80,14,45),(0x42e1b09112cb612938fecc,16,16),(0x624e8a71eb386a4eee7bc,16,32),(0x9cc9e384ec4f05e69457e,16,43),(0x576b0d8f034844ec118506,16,45),(0x3e277d418a89ff023eb90a,16,47),(0xd7adc30fac01e656b90c6,16,51),(0x339a534f1f47342bc89250,16,58),(0x45bf3c77c6246a1b2b3b8e,17,48),(0x1489d8920d1efce2b0f2a2,17,58),(0x1336d85b40a0812fec3628,19,58),(0xd3750359e38d7eb6836de,19,62),(0x1fd50d1f32da85ab491ec0,20,24),(0x102e502d1d4814a8e02c07e,20,46),(0x334e2419280bfedcc68216,21,53),(0x1c188915e7c2b40b855524,22,45),(0x559b12c45b8c2035911608,22,46),(0x56d79a0b94408cecb578a,22,61),(0x24780001ce1d5195086fcc,23,29),(0x4cbfd2e3351a80c42f394,23,43),(0x50118dab38df623cd9d748,23,55),(0x1a64acdaa51797d55fcb2c,24,25),(0x4d73ad14f559023f15e312,24,45),(0x1b67b8092c3bb43c7c422c,24,47),(0x8a8e5f3bd599b7199a265a,24,58),(0x78633f5076b25123bbdc4,25,29),(0x1a03bcc3997a8a9b08638,25,43),(0x17b66dfe0d4ca59f4c06b6,25,53),(0x16576cf5507ed0ac8526ec,25,59),(0x9b6c4fd950234e29b73236,25,62),(0x467e3e9530655293b79ca6,26,45),(0x28607f8f7da1ecce0f33b4,27,46),(0x388aa1f982ef6e8609c17e,27,55),(0xa1ac449968bd66b81f7ab8,27,61),(0x41c38e7ddfddb38fc7d3e8,30,31),(0xee93159e960eb8c2d8572e,30,60),(0x5c63b0bd9f7505d2876ac,31,43),(0x2e42b4cd8ca2274130e3e8,31,52),(0x35bf42178f6a39d0a05e72,31,55),(0x69df63f17a62e40bb58cca,32,44),(0x7b3ffcda711ee8e0ee1f06,32,59),(0xece33c75e99f7ac6040ea,33,55),(0x4a159389e4b96dc4df72,38,43),(0x311d53ad57cf0dac1fb3c,38,55),(0xfe026be3312c4a163e9e6,39,40),(0x22ebbbd7cb6854e95a1f3,40,43),(0xf7e5d80d375d69c109a2d,40,55),(0x1919d52cdd2bdb32656d,40,60),(0xecca59d43a21fe886022f,40,61),(0x502967ab8c58fc51370a,41,43),(0x4bdffe97bb8490a26d882,41,55),(0xe5a04540eaa875edbcdc,42,43),(0x1c0fe64a60be52c30d9049,42,45),(0x23a9bbeddaf3b87034cbdc,42,55),(0x104823168b10ab94bca5e4,42,60),(0xaa36709e3de1b3c5ac82c,42,61),(0x3ebc6ce2448bd499ae8c,42,62),(0x1fb5e62dbd15a74c2cfc9,43,46),(0xa07dd4b005107e77f9f20,43,52),(0x25dd3f3eb38fa520d5541,43,58),(0x2d000f5f0457328a6ed814,43,62),(0x6ffd60c06dfe74a350d84b,51,51)]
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
theorem conclusion : AffineWireTree.Solves t2264 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2264

namespace W113Vega13.C08.N2265
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2265
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2265.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 25 → CachedRows.Data := ![⟨2,0xac1a9ee53308f292724,0x2000100111100,[.raw 2 0x3fdf55f 10 0x12f020133012e012c06]⟩,⟨2,0x5ed1db5ad0924bbbbb0,0x1000200110100,[.raw 2 0x1fff5df 21 0x13a020f3c05370a34021f04180216020d28031411]⟩,⟨2,0x102c8423fe0058b076c,0x1000100120100,[.raw 2 0x1fdf7df 31 0x13a0202f73901af3701962e062b01281927501f0a1a46183c10140d039017]⟩,⟨2,0x6f237baa711da035a56,0x1000100121100,[.raw 2 0x1fdf75f 21 0x12f0214391437012b0f27021e081b0214100d3c11]⟩,⟨2,0xe8b8a1e0553bc61ed72,0x1000100110200,[.raw 2 0x1fdf5ff 10 0x13a0201320209020306]⟩,⟨2,0x2ae92f3a2b81bf1392c,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12f020132020904]⟩,⟨2,0x80c2f1a5cefea590760,0x110012000111,[.raw 2 0x35f7fd5 10 0x13202012f012e012c06]⟩,⟨2,0x5e52c9107a400b2fbde,0x1210010001111,[.raw 2 0x1df7f55 8 0x133020304013002]⟩,⟨2,0x4099c5317e570b38494,0x2110010000111,[.raw 2 0x35f7fd5 10 0x13302012f012e012c06]⟩,⟨2,0x8c0c7416b51f47d6832,0x1210010000111,[.raw 2 0x1df7fd5 6 0x13302012c02]⟩,⟨2,0x8bde5f89b308a103e2,0x1110010001211,[.raw 2 0x15f7f75 14 0x133020304013d013a0137020908]⟩,⟨2,0x29cf7e4ee8e437284fe,0x1001102110000,[.raw 2 0x1f5f5ff 12 0x13a012e012c060132020304]⟩,⟨2,0x27963314ba58e9da03c,0x2001101111000,[.raw 2 0x3f5d57f 10 0x12f012e012c06013302]⟩,⟨2,0x4620273a754437286,0x1011012000011,[.raw 2 0x1d77ff5 10 0x12e020132012f012c06]⟩,⟨2,0x8c8fe111ebeef13f940,0x1101021010011,[.raw 2 0x177ddf5 16 0x13b01370133012f012e02030c013e02]⟩,⟨2,0x910420d6415e8b74f7e,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0x3a7513bf33c4c8e2f02,0x1121001010011,[.raw 2 0x177ddf5 17 0x13a023901330130012e020c020d013e02]⟩,⟨2,0xc711fbe6e90a1b78f6c,0x20110101100,[.raw 2 0x3fd775f 17 0x13e02013a023901330130012e020c020d]⟩,⟨2,0xa9715bad4c3e9f97a6,0x101101010021,[.raw 2 0x375ddfd 6 0x13b02012d02]⟩,⟨2,0x2714bc0e51486a6430c,0x101201010011,[.raw 2 0x377ddf5 6 0x13b02013102]⟩,⟨2,0x5f9945a40257abc9d00,0x1001001210011,[.raw 2 0x1f7ddf5 16 0x13b012f012e022308013e0133012c06]⟩,⟨2,0x55988d32103f266cd68,0x1001001211011,[.raw 2 0x1f7dd75 18 0x13b012f012e022302030a013e0133013006]⟩,⟨2,0x531801f38a981fc67a8,0x1010010200111,[.raw 2 0x1df7fd5 11 0x192d012b012a1907012c02]⟩,⟨2,0x517cc9a9c515a8ec30a,0x1010010201111,[.raw 2 0x1df7f55 23 0x2932d082b032a281f28160a1528120a1002ac11013002]⟩,⟨2,0x4620f3b525402c525c0,0x110101011002,[.raw 2 0x35ddd7f 10 0x13602013b0135012d06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2265.length) := [(0x4294be2560592d446708,3,15),(0x109910bb74106f3bbde8,3,16),(0x32cdd20e422163b0476,3,40),(0x16d20c81c1ab6b121534,14,46),(0x7371a493189f5664714,16,43),(0x3cb56478dca64d53b9ee,16,45),(0x205c91fe6fb532a053c,16,47),(0x64fd277e3be6b0cf6e0,16,57),(0x45a189d5ec7b13bbb5e,16,61),(0xd7f5b65f70a11c3d682,17,47),(0x11b30fdf7926cd91192,17,59),(0x21df7fc31f866169e498,18,35),(0x318667add1bc2234d168,18,59),(0xe70db8a68b7f6a413b0,19,59),(0xa6549ee131b2cad38d6,20,45),(0x9632435d3a773d7f352,20,55),(0x9bfe9ef108f6db6e4,20,61),(0x7015a20064b0a023db0,21,59),(0x1e7e5129d00173e7dae0,23,45),(0xb94171a511440f6e412,23,59),(0x180778784dc167a15028,24,35),(0x507b0a24f2bd97b31e,24,43),(0x297dc6eee2d58ddfdea8,24,45),(0x61a59d87ec6fc60830,24,48),(0x26fd9c64eb9474d1a690,24,58),(0x479e8092bc5e9605bd6,25,45),(0x75ba32951e9c808e994,25,46),(0x22aeb02a16cce29dca8,25,53),(0x20f8909d60be297bc20,25,58),(0x16a06a17e7de58976b14,25,59),(0x1bb3ecbeb2e515747e8,25,60),(0x6fac36b63e7cd294c0,25,61),(0x4292d63a2f40867d9af2,26,46),(0x2eb5653a720276918c,27,55),(0x726f293c8039ccda3b8,27,60),(0x17ddf7617ddcd27a6e,29,43),(0x222d86dc234835bd6c0,29,52),(0x6bf64aef1e8b035ee86,30,60),(0x13f5cbb72224be6304e8,31,55),(0x1d8a335e059ed554c308,32,59),(0x185168311ccd7bc5e76c,33,59),(0x2f8e57a5d26dc2407be0,35,53),(0x122d12efb351de6ae08,36,43),(0x21854d6ee4b031e3dae,38,55),(0x3f99a7cf576671e1dc,40,43),(0x12fd8ca98d8438e3a1d,40,55),(0x8aa32b3b5a1ec8ec9cf,42,45),(0x389d1d64ee8f9e4708a,42,55),(0x602a536f410d80a0db3,42,59),(0x7dee04659133a72ce3,43,43),(0x75d2248bb4532fa7ccc,43,44),(0xf69cc5a4b5a3b0797fe,43,46),(0x4cccd68d6560e1652f5,43,47),(0x4e222b0c972c302809b,43,55),(0x88a4f6c116f535cff4,43,58),(0x54dacfe37d1386890e,43,59),(0x371cae9533925d5bd0d2,46,46),(0x3a442806ec9b9c60cfd0,46,57),(0x2e8b61e83593b94f09fd,46,61),(0x6622803b49d54f7e204,48,62),(0x70b14d4a0a37c3f6bc06,51,51),(0x527f3b0153a8ab3a1a,52,57),(0x185fc8d5a96692493a,52,61),(0xfa2b905ff5f7f6a9d0d,58,58),(0x2ca3f92dff1f93f13e1c,59,61),(0xafd22fdc7941c5a7d532,60,62),(0x994571f7b29bb69822d4,62,62)]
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
theorem conclusion : AffineWireTree.Solves t2265 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2265

namespace W113Vega13.C08.N2267
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2267
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2267.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0x272e845ac9212a33178,0x1001100110200,[.raw 2 0x1f5f5ff 10 0x13a0209040132020304]⟩,⟨2,0xd93dbfc8b543c1ddf48,0x1001100111200,[.raw 2 0x1f5f57f 8 0x12f020904013202]⟩,⟨2,0x8528012eb7990f13448,0x1000100121100,[.raw 2 0x1fdf75f 21 0x12f0214391437012b0f27021e081b0214100d3c11]⟩,⟨2,0x86749e9b7c0db9b1f90,0x1001102111000,[.raw 2 0x1f5f57f 10 0x12f012e012c06013202]⟩,⟨2,0xab253983fecf448ec7c,0x1001102110000,[.raw 2 0x1f5f5ff 12 0x130012f012e060132020304]⟩,⟨2,0x516641b3e29c8e17f6c,0x110011001211,[.raw 2 0x35f5f75 10 0x132020304013a020904]⟩,⟨2,0x6ae62211153422422f4,0x1020110100100,[.raw 2 0x1fd77df 23 0x193b143a05350f340525041d021b021802141e13013902]⟩,⟨2,0x617a08c20f27c80c618,0x2110010000111,[.raw 2 0x35f7fd5 10 0x13302012f012e012c06]⟩,⟨2,0x69dc692a44f0252e048,0x1210010000111,[.raw 2 0x1df7fd5 6 0x13302012c02]⟩,⟨2,0x29866f3c56e8218b76,0x2110010001111,[.raw 2 0x35f7f55 12 0x1330203040130012f012e06]⟩,⟨2,0x5b82998de4a5e52454e,0x2011011000011,[.raw 2 0x3d75ff5 10 0x12e020133012f012c06]⟩,⟨2,0x1b4d4d052ccc0d94502,0x1011012000011,[.raw 2 0x1d77ff5 10 0x12e020132012f012c06]⟩,⟨2,0x144af56fc574fd7e9fe,0x111011020011,[.raw 2 0x3575ff5 21 0x14391437012b0f27021e081b0214100d3c11012f02]⟩,⟨2,0x2ad2b29d5e94f7fc1da,0x1001010100112,[.raw 2 0x1f777d7 8 0x135020104013602]⟩,⟨2,0xf8baad4d0b634f09bae,0x120101010011,[.raw 2 0x37dddf5 12 0x13a0139013406013b020904]⟩,⟨2,0x42cd1ad0545c428068e,0x121101010001,[.raw 2 0x375ddfd 19 0x53b0a3605350530061d0218020e0f0f012d02]⟩,⟨2,0xfb98ba1543127095c4,0x1021010101100,[.raw 2 0x1f7775f 12 0x13b020904013a0139013406]⟩,⟨2,0x3373c353120b6269a3c,0x1010010201110,[.raw 2 0x1df7f57 11 0x12d02192c012b012a1907]⟩,⟨2,0x1173dcdcfdc7f983a0,0x1001000211011,[.raw 2 0x1f7fd75 25 0x13c02143b0f3a19370f340a310530012a0a20061f061b3715]⟩,⟨2,0x41c1d9d27b4cf01e0e0,0x1001010210011,[.raw 2 0x1f77df5 37 0x1823c283a5f3714354b344633192e032b061d121916181c14320101c81b013b0138012c06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2267.length) := [(0x74b05ff6ebf7f8cb148,3,43),(0xb4077ad1cd35ad1493e,13,60),(0x1f175f554f35014ed0fc,14,60),(0x355c87f781245326958,15,52),(0x72b13054dd53fc03d0,16,30),(0x4773ca76fcd624c99c,16,43),(0x135e5cfaf908ca44724,16,47),(0x36b8ab3f41a6482b7aa,16,58),(0x9eb2a58729dcf9acbd8,16,59),(0x1dbdcffb6268c909866c,17,58),(0x93ea58c9bcd6d755a62,18,45),(0x386c1e45a86ea48118de,18,55),(0x1224570401fb7b2e784a,18,59),(0x5f2756c5f15b0c4f262,19,58),(0x5e56546ccb23e3fcd94,19,59),(0x255dba5f831f25f862f4,19,60),(0x14d6486f2b46927e62a0,20,39),(0x41f4ee45ff61a7349b62,20,48),(0x2ffde11a74d6c917a53c,20,59),(0xb09e55146c72190d560,23,59),(0x2a41bc5bb482c323d1e,24,43),(0x2108a8f6ef7d57d4b024,24,45),(0x1d8999f99584d5057524,24,55),(0x1e1df6029078cc8cf82,24,59),(0x1cc89c220b29d0c7202e,24,60),(0xd353a51bea547264674,25,46),(0x1d8990cd5a1a343255c,25,51),(0x11dcf4d2ce523d7d8b10,26,58),(0x160122ef09e207150b0,26,60),(0xb372181d177e0646716,27,48),(0x401fcff2e308778ac3e,27,52),(0x3e48a597de4a4229f66,29,43),(0x4f09369ceb00e008f96,29,44),(0x980a2c724408f9b3d08,29,48),(0x351e2f205318afc66156,29,55),(0x155a90a7cf0bbaf54050,30,52),(0x948fdc504626db1119a,31,52),(0x150972c146376e607e4c,32,52),(0x1e62c47e508f140584f0,33,44),(0x599a6dc24ce99ce2fa8,35,51),(0x6d46713be808609bf5,38,52),(0x97624060b5e53bff6b,39,39),(0x505326e79ed493657012,39,52),(0xef9b5024b947fa171,40,43),(0x15ca4c2a0a615a9a1fa,40,55),(0x328647ee7e9168b4e56,40,60),(0x932626280caf7ac11,41,59),(0x1ec41dc59ba4662151e,42,55),(0x271226fc93df5ad8b6d,42,58),(0x1c562578d3038598396,42,59),(0x42fa56c7099b2636d2,42,60),(0x15ac7ece8ecd282d012,43,44),(0x95f52e1440c25cf712,43,46),(0x70f2496d42561e170a7,43,47),(0x9e6d71942ff46ecbe65,43,52),(0xb5f46bd5f87dc95ea1,43,55),(0x506ea4c0287290235dc,43,59),(0x58b163fd1aa3d32d12,43,60),(0x3935855d6618077e1a18,44,47),(0x152bf3b7363e19064365,45,53),(0x2e11ab12b34e9dadae16,46,46),(0x3b4406d70d676c04d9a7,46,50),(0x31dea3a8bc571d02c6e5,47,47),(0x182ee975515d47612c45,48,58),(0x4b3330fdeedf4d8bdcec,51,51),(0xf06d48ddfa17be6a07c,51,55),(0x12ea606f00adfde821c8,51,60),(0x31123b722531f7511b4f,53,55),(0x1690ce41d91dbad8e808,53,60),(0x9e1396eb4bfab91332e,54,54),(0x2b8e2bc2e6440859b1d3,55,58),(0x272d2f380a2052e71c50,60,60)]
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
theorem conclusion : AffineWireTree.Solves t2267 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2267

namespace W113Vega13.C08.N2269
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2269
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2269.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 25 → CachedRows.Data := ![⟨2,0xa977cdeb578f77b4ce0,0x2110010000111,[.raw 2 0x35f7fd5 10 0x13302012f012e012c06]⟩,⟨2,0x7bb9ab8805f4f95016c,0x1210010000111,[.raw 2 0x1df7fd5 6 0x13302012c02]⟩,⟨2,0x5e118678f27d15e4e64,0x1001102110000,[.raw 2 0x1f5f5ff 12 0x13a012e012c060132020304]⟩,⟨2,0x6b3f3f0f67d9e4c7260,0x1001102111000,[.raw 2 0x1f5f57f 10 0x12f012e012c06013202]⟩,⟨2,0x3123230e6b348e7b684,0x101102111000,[.raw 2 0x375f57f 10 0x12c020132012f012e06]⟩,⟨2,0x2cbe7e3a7afbcdddfde,0x1001100110200,[.raw 2 0x1f5f5ff 10 0x13a0209040132020304]⟩,⟨2,0x830cf53a01b68909d62,0x1001100111200,[.raw 2 0x1f5f57f 8 0x12f020904013202]⟩,⟨2,0x364233515538a3d4f6c,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0xef96085883f3fbd459e,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12f020132020904]⟩,⟨2,0x12980b8c0cecac1379c8,0x1000100121100,[.raw 2 0x1fdf75f 21 0x12f0214391437012b0f27021e081b0214100d3c11]⟩,⟨2,0x5071c4b9515ce3609d6,0x1000200110100,[.raw 2 0x1fff5df 10 0x13a0201340209020306]⟩,⟨2,0x13f065c4df82ff490c0,0x1000200111100,[.raw 2 0x1fff55f 8 0x12f020134020904]⟩,⟨2,0x369e60574dc5a054018,0x110012000111,[.raw 2 0x35f7fd5 10 0x13202012f012e012c06]⟩,⟨2,0x85f419e1b72c418b02c,0x110012001111,[.raw 2 0x35f7f55 12 0x132020304013a012e012c06]⟩,⟨2,0x890e5eeefcf2dc39824,0x110011000211,[.raw 2 0x35f5ff5 8 0x13202012f020904]⟩,⟨2,0x242e5d2b357294a0794,0x111211001011,[.raw 2 0x3575f75 10 0x1340209020306013a02]⟩,⟨2,0x5c344f51ecf286355ec,0x120101010011,[.raw 2 0x37dddf5 19 0x1e3d1e3a1e3401290a210c1d550d013b020904]⟩,⟨2,0x1d1a69c93b3a501ecd80,0x121101010001,[.raw 2 0x375ddfd 26 0x323c323b193919363235012b0126461d0a181412019615012d02]⟩,⟨2,0x1e11a3a0208579f7824,0x1020110100100,[.raw 2 0x1fd77df 34 0x1fa3c04a63b04a63a01af3502ac34032b032a05290528461d019614079d17013902]⟩,⟨2,0x108df56992a4629adac8,0x10110201110,[.raw 2 0x3dd7f57 12 0x12702013d01350130020c08]⟩,⟨2,0x149016ba8552363ac28,0x1010012000111,[.raw 2 0x1df7fd5 10 0x132012f012e06012c02]⟩,⟨2,0xc55a6a19f70e9fc5bb4,0x1001001211001,[.raw 2 0x1f7dd7d 18 0x13d0135012f012e012c0a01330130012706]⟩,⟨2,0x4d4932061b1fba1aa8,0x110110200100,[.raw 2 0x35d7fdf 18 0x13c022204013d0135012f012e012c02010c]⟩,⟨2,0x18fc36e7ee9fc7313d0,0x110110200110,[.raw 2 0x35d7fd7 18 0x1330130012706013d0135012f012e012c0a]⟩,⟨2,0xa9b78733abe3a0d6990,0x110001021011,[.raw 2 0x35fdf75 29 0x13d0203db3a01af37072b0c290526781b321a0284184614460e07b615]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2269.length) := [(0x1711a1679ba88d8a8630,3,38),(0x7400c8bf328936c8ed0,13,61),(0x33dc56b667e3ee41fd4,14,14),(0x1e31d9970657ac3fb504,14,53),(0xf7c9b6d4bd009622f5c,16,16),(0x581f36149bba79de134,16,43),(0x396ad32ed899d6cf82dc,16,45),(0x1dbbdc3b67472f2a6484,16,58),(0x75796bdb6609998f338,16,59),(0x27dc9e7f8a430dcae82c,16,61),(0x220f17b573ca585f1808,17,48),(0x4e789189a0e3b7e0ec64,17,58),(0x4a35dd966e56536910ac,18,53),(0x336b84e508d6f1826ed0,18,55),(0x1b02efabe5cec36efe16,18,58),(0xb13ee4a01bd89470beb4,18,61),(0x9a92640c363f743550,19,19),(0x70fbb473a3cef2f8fe4,19,51),(0x12cc5e613b7340e6e140,19,55),(0x1079af48df97c78ec144,19,58),(0x64767fde1944fb9c2ec,19,61),(0x45499f95f5aba72b6b84,20,44),(0x14ff23e0cf954acf8664,20,55),(0x20bff78a5351c1c9ae28,20,59),(0x12a7bcd92b2990f7fa64,22,46),(0x312a13d3f6fd6df54c,22,53),(0x21cd52f309c08b7c5a1c,23,48),(0x2e130c35f14e543205c,23,55),(0x7a1178094d1631d6d64,24,43),(0x3b8562209ff5b314be0,24,44),(0x223ea4ee9a9e97635ec4,24,48),(0x1ab08aec7d305d43c838,24,59),(0x6f5ebbff6642637de20,24,61),(0x37b270d74c486844279c,25,46),(0x327b564ae72e134e3f0,27,46),(0x208cc2d31fbe1df4de84,27,61),(0x1aa730bc358dd679a6a0,29,29),(0xdd98a6941b326d04310,29,30),(0xa083ed040d8b57d0af8,29,32),(0x11ff807a26fd27c40ee4,29,39),(0x229881a26af9fab0ee68,29,55),(0x25131efb154454f8f598,31,45),(0x13307478667366761270,31,55),(0x5dfe4f3f2aa842aba2c,31,59),(0x21d67a5178f460e3ef90,31,60),(0x1be95a79917e10ed9754,31,61),(0x2ac8fea02dfe56f2cce4,32,52),(0x39048d32b4598026a72e,39,39),(0x55c22037a50ecc76cf42,39,52),(0x2d31d6ac12264c4621a,39,60),(0xf0a90d566d45e657a0,40,53),(0x1c962dc6ffaf1ba1bd4,42,53),(0x25b24b2a608d16eee8c,42,55),(0x6ad9ff28097cd57b5d,43,43),(0x80600249ca8d08f8191,43,44),(0xe2e1ae19b1f08e77dc2,43,46),(0xa432aa2971c8a9b093,43,47),(0x6acdd960ca7cbbd92e1,43,48),(0x4376d94ac708e7edcb6,43,52),(0x11cfedb62774f8a1e5c,43,55),(0x32e9eac376360de937a,43,59),(0x90a3d979a0564068dee,43,61),(0x1c33e1d3bd1769f7cb5d,44,58),(0x1908c5d617a936eb4e52,46,46),(0x30cdae3f33f8ec5126bf,51,51),(0x4148cd2b303f0726933e,51,61),(0x9d21a7cef9c568a5408,52,59)]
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
theorem conclusion : AffineWireTree.Solves t2269 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2269

namespace W113Vega13.C08.N2271
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2271
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2271.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x23124,0x1001102110000,[.raw 2 0x1f5f5ff 12 0x13a012e012c060132020304]⟩,⟨2,6044,0x1001102111000,[.raw 2 0x1f5f57f 10 0x12f012e012c06013202]⟩,⟨2,7061,0x2001101111000,[.raw 2 0x3f5d57f 10 0x12f012e012c06013302]⟩,⟨2,22043,0x1001100111200,[.raw 2 0x1f5f57f 8 0x12f020904013202]⟩,⟨2,73524,0x1210010000111,[.raw 2 0x1df7fd5 6 0x13302012c02]⟩,⟨2,64467,0x2110010000111,[.raw 2 0x35f7fd5 10 0x13302012f012e012c06]⟩,⟨2,45201,0x1000200111100,[.raw 2 0x1fff55f 8 0x12f020134020904]⟩,⟨2,29212,0x2000100111100,[.raw 2 0x3fdf55f 10 0x12f020133012e012c06]⟩,⟨2,15820,0x1000100120100,[.raw 2 0x1fdf7df 31 0x13a0202f73901af3701962e062b01281927501f0a1a46183c10140d039017]⟩,⟨2,17496,0x1000100121100,[.raw 2 0x1fdf75f 21 0x12f0214391437012b0f27021e081b0214100d3c11]⟩,⟨2,58129,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12f020132020904]⟩,⟨2,2955,0x201101111000,[.raw 2 0x3f5d57f 6 0x12c02013302]⟩,⟨2,37639,0x110011000211,[.raw 2 0x35f5ff5 8 0x13202012f020904]⟩,⟨2,28750,0x101101211000,[.raw 2 0x375dd7f 11 0x12c02192d012b012a1907]⟩,⟨2,59145,0x1001010100112,[.raw 2 0x1f777d7 8 0x135020104013602]⟩,⟨2,0x2ac1a,0x120101010001,[.raw 2 0x37dddfd 12 0x13e013a013406012d020904]⟩,⟨2,33352,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0x2c09e,0x20110101110,[.raw 2 0x3fd7757 17 0x12702023e013a01330130012e020c020d]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2271.length) := [(1819,0,0),(3258,0,1),(3575,0,2),(3219,0,3),(2586,0,4),(3221,0,5),(2611,0,6),(3506,0,7),(3043,0,8),(2675,0,9),(3625,0,10),(2479,0,11),(3182,0,12),(0x6e481,0,55),(1695,1,1),(3233,1,2),(3169,1,3),(3098,1,4),(2979,1,5),(3349,1,6),(3410,1,7),(3043,1,8),(3269,1,9),(3149,1,10),(2669,1,11),(3568,1,12),(0x2bd94,1,25),(0xf8186,1,31),(0x10ffaa,1,45),(0x3ab50,1,46),(0x12e7d9,1,51),(0x24278c,1,59),(1740,2,2),(3149,2,3),(2913,2,4),(3015,2,5),(2664,2,6),(3227,2,7),(2953,2,8),(2650,2,9),(3744,2,10),(2968,2,11),(3299,2,12),(1583,3,3),(3290,3,4),(3157,3,5),(3209,3,6),(3143,3,7),(3191,3,8),(3202,3,9),(3163,3,10),(3189,3,11),(3155,3,12),(0x32d8a,3,21),(0xd209f,3,32),(0xb67e1,3,35),(0x189f1,3,40),(0x2f376,3,43),(0x1b25f8,3,59),(1863,4,4),(3170,4,5),(3701,4,6),(2988,4,7),(3210,4,8),(3613,4,9),(2675,4,10),(3739,4,11),(3496,4,12),(1840,5,5),(3157,5,6),(3076,5,7),(3657,5,8),(3397,5,9),(2902,5,10),(3383,5,11),(2374,5,12),(2146,6,6),(3259,6,7),(3359,6,8),(4156,6,9),(2198,6,10),(3168,6,11),(3447,6,12),(1791,7,7),(3058,7,8),(3269,7,9),(3107,7,10),(2243,7,11),(3450,7,12),(1861,8,8),(3537,8,9),(2758,8,10),(3459,8,11),(2308,8,12),(2102,9,9),(2134,9,10),(3126,9,11),(3139,9,12),(2206,10,10),(3348,10,11),(3381,10,12),(2754,11,11),(2521,11,12),(57437,11,35),(2389,12,12),(0x9bc86,12,55),(8915,13,43),(17669,16,43),(38136,16,50),(69136,19,55),(0x35410,19,58),(0x1d49a,21,55),(79562,22,55),(0x63bd5,24,35),(0x4a427,24,58),(87848,25,46),(59565,25,57),(0x22066,25,58),(61895,27,58),(10509,29,43),(0x3fca9,29,58),(0x2a95a,31,60),(0x1528f5,34,35),(0x32f37,34,59),(47635,35,51),(0x24417f,35,61),(3399,35,62),(0x1a22d,36,43),(0xa525b,36,55),(0x2b101c,36,58),(0xc97f7,36,59),(0x52c73,36,62),(0x23ee1,39,39),(0xb9ba2,39,44),(0xe279c,39,48),(0xc2c02,39,52),(0x43012,39,59),(0x32b4f,39,60),(7820,40,55),(919,43,43),(6793,43,44),(34774,43,46),(12778,43,47),(65510,43,55),(12015,43,59),(55191,44,53),(0x987dc,44,58),(0x1081e4,45,61),(0x62172,46,55),(90775,47,59),(0x37815,48,48),(83658,48,58),(0x36a11,51,55),(98340,52,57),(0xba9c2,52,62),(0x4f5c6,54,55),(0x44e68,55,56),(76817,55,59),(0xfd629,59,61),(0x4035c,60,60)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(946,![16,-1,-1,0,-22,25,-7,12,23,7,-12,-31,-40]),(56918,![0,1,-1,0,0,-1,2,2,-1,2,-2,-4,3]),(22,![0,13,-5,0,4,-10,22,17,-7,18,-19,-40,27]),(1964,![25,7,23,0,-26,-13,-34,12,-20,-35,40,-31,20])]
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
theorem conclusion : AffineWireTree.Solves t2271 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2271

namespace W113Vega13.C08.N2272
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2272
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2272.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0xcf6df18ac96b2dae12c8,0x1001102110000,[.raw 2 0x1f5f5ff 12 0x13a012e012c060132020304]⟩,⟨2,0x14129717211f33416605ce,0x1001102111000,[.raw 2 0x1f5f57f 10 0x12f012e012c06013202]⟩,⟨2,0x185fe3d140c48912d9b5a2,0x2000100111100,[.raw 2 0x3fdf55f 10 0x12f020133012e012c06]⟩,⟨2,0x1e293fbe1cc08dff6aec9e,0x1000100110200,[.raw 2 0x1fdf5ff 10 0x13a0201320209020306]⟩,⟨2,0x3952b7fed924dca4d22762,0x1000100121100,[.raw 2 0x1fdf75f 21 0x12f0214391437012b0f27021e081b0214100d3c11]⟩,⟨2,0x19b3372533a8e5f725e224,0x110012000111,[.raw 2 0x35f7fd5 10 0x13202012f012e012c06]⟩,⟨2,0x1279bda1b692b8308b1fb0,0x2100100110100,[.raw 2 0x37df5df 12 0x13a0133012c06012e020304]⟩,⟨2,0x14016e5f2ffd6c666b2be0,0x2110010000111,[.raw 2 0x35f7fd5 10 0x13302012f012e012c06]⟩,⟨2,0xe37ef7becdacddb38a8c0,0x1210010000111,[.raw 2 0x1df7fd5 6 0x13302012c02]⟩,⟨2,0x13471fab9c1de9c1b57a72,0x101101210000,[.raw 2 0x375ddff 23 0x1300202932d082b032a281f28160a1528120a1002ac11]⟩,⟨2,0x115b99d99750d373786ea,0x1011012000011,[.raw 2 0x1d77ff5 10 0x12e020132012f012c06]⟩,⟨2,0x3ad17a4f29de43adab4306,0x1001010100112,[.raw 2 0x1f777d7 10 0x13e0139013506013602]⟩,⟨2,0x1dc8d16a0efcae451501aa,0x1010010200111,[.raw 2 0x1df7fd5 11 0x192d012b012a1907012c02]⟩,⟨2,0x382374a184bd60297bd1c,0x1010010201111,[.raw 2 0x1df7f55 23 0x2932d082b032a281f28160a1528120a1002ac11013002]⟩,⟨2,0x1be686610fc83f2db1f3e0,0x1001210100100,[.raw 2 0x1f777df 8 0x13d020139022404]⟩,⟨2,0x1e125f8b000f69ac048518,0x1020110100100,[.raw 2 0x1fd77df 28 0x193e1e3d193c553b1e3a05343231012b012a0129161d018717013902]⟩,⟨2,0xd12405fbfacdbd62449d2,0x110201011001,[.raw 2 0x35fdd7d 8 0x13602013e020904]⟩,⟨2,0x1257456e549d9f9535c07a,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0xcebbb9af4a1382dd411a2,0x120101010011,[.raw 2 0x37dddf5 12 0x13a0139013406013b020904]⟩,⟨2,0x17ddca0349fa72ca7c5904,0x121101010001,[.raw 2 0x375ddfd 28 0x323c323b193919363235012b0128461d0a180a120a11019617012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2272.length) := [(0x25f2693be76b03b3756db0,3,38),(0x506d0dcf4db10b918efe,3,40),(0xf7a715fdcdd9c4eb4f3c,13,57),(0x15f2f79af27f1cf7124bea0,14,35),(0x19e491346f7b835e9e5260,14,55),(0x29cea1ca61d055a5b604c2,15,62),(0x3b34eff893dc4d4d94224,16,35),(0xe7dfecd4d7f64546c984a,16,43),(0x998287eb427375d137ec4,16,50),(0x5c34a24f01a1b96fe1908a,17,47),(0x1e42288e10591e0b049742,17,51),(0x598af92dcf86e186f1b11a,17,55),(0x53cc3e5344c7b6ed89b252,17,62),(0x95e0b3cc61654eff7f8288,18,35),(0xdbcd675f0ed2feb5f3a56,18,47),(0x3da06709fd1bee05439bf2,18,57),(0x49ed90decb5919003cc99c,20,55),(0x7c843c72228af0bbce1324,20,59),(0x7ae85a358a26a226482fd0,22,34),(0x4d2fdb175af3f123aff9ce,22,46),(0xfaae1ca4448c063fb54b6,22,53),(0x38e61b72b8eec5750c6f04,22,59),(0x17854edc8f214dbf3e8cd02,24,35),(0xc939378072ed20938d9a,24,43),(0x2b75042cf8c292eefcbf8,25,46),(0x18b675e9e1dd2853da1ab0,25,51),(0x7329683b750cbace8ffca,25,61),(0x10b4458aedf063518294fc,25,62),(0x9320a9c276240f793599de,26,46),(0x10c98fbdba246b476140f78,26,62),(0x2699ed4509143759cbe940,28,59),(0x2280303ab950481d51260c,29,29),(0x2307abd3caa8523426b8c8,29,31),(0x40c6868131ade596ad8364,29,39),(0x5e929215bf71307b86a84,29,43),(0xe474369193d011227f54a,29,46),(0x4c22fdf0806e30c0d99058,29,55),(0xe2cbd2df2903dd5e3abd2,31,52),(0x82904619052e5d2c0d448e,32,62),(0x36bc5a28ef097ff70e4170,33,51),(0x208c6c8e424acdec69eb16,33,62),(0x446efbd1328e4c22c7e7,35,42),(0x20e4c3ed16f1efc2e2c4c3,35,61),(0x4c859f58770edbd92fc0b,38,55),(0x1263d6c3ffaef412bc442a,38,62),(0xfb61f2aadfad528f5dab32,39,39),(0x85f354180578a6ca4f798f,39,52),(0x71c5e396577faafed7ef,40,43),(0xb41963b649c88d1b54441,40,55),(0x6563c27004ce22a73bec3,40,57),(0xa448d822168560e0c782,40,59),(0x2cd79cb3a1e9f9c8e60b2,41,55),(0x11774e9fbaafc427c79c38,42,48),(0x3e696e25be8350d3a9cf3,42,55),(0x1477706e7e3ee54c81d405,42,59),(0x124980658b0d844b48abbc,42,62),(0x1a7ff9ebb0e2b38f1ccc9,43,43),(0x24a61df271cdd77047e01b,43,44),(0x1ba77f58f2e5408e53bc80,43,46),(0x312daa65f388fcd82c883,43,52),(0xa04ab49609b93211bf5e0,43,55),(0x151b727ebd4c729fe0ca35,43,59),(0xaa2b23ee32f9ede37f71b,43,62),(0x71189e4ed2689dfa59d80b,45,51),(0x110cc9a095c231a13f4a9f6,46,46),(0x268cc0823f1e34e97b5617,46,53),(0x5c61f1fab7f85baa3a1081,46,55),(0x900af2211e751c5d14cdbc,50,51),(0x10734ea2393b12d275bcb5e,51,51),(0x37a3e679a95506e347a9ea,52,60),(0x3dab44f7a2f0fd84b516e9,58,62),(0x40e02b142623489761016e,60,60)]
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
theorem conclusion : AffineWireTree.Solves t2272 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2272

namespace W113Vega13.C08.N2274
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2274
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2274.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x2c8893c50720c0,0x2000100111100,[.raw 2 0x3fdf55f 15 0x12f02013a01330130012e020c020b]⟩,⟨2,0x36e46d71d04c680,0x1000100121100,[.raw 2 0x1fdf75f 21 0x12f0214391437012b0f27021e081b0214100d3c11]⟩,⟨2,0x1542ebe73531ec0,0x1001100111200,[.raw 2 0x1f5f57f 8 0x12f020904013202]⟩,⟨2,0x7e58fda977b140,0x2110010000111,[.raw 2 0x35f7fd5 10 0x13302012f012e012c06]⟩,⟨2,0x1250b361530c680,0x1210010000111,[.raw 2 0x1df7fd5 6 0x13302012c02]⟩,⟨2,0xd7ca079be47de8,0x1001102111000,[.raw 2 0x1f5f57f 10 0x12f012e012c06013202]⟩,⟨2,0x17ad8c118a3fb8,0x1001102110000,[.raw 2 0x1f5f5ff 12 0x130012f012e060132020304]⟩,⟨2,0x1ad8f23caad2f60,0x1001010111002,[.raw 2 0x1f7757f 33 0x3db3b643902c52e03a92d02c52c222b0428281901d21814171416089a17013802]⟩,⟨2,0xa920930c072b40,0x110012001111,[.raw 2 0x35f7f55 12 0x1320203040130012f012e06]⟩,⟨2,0x828a3b9976bea0,0x1001010100112,[.raw 2 0x1f777d7 8 0x135020104013602]⟩,⟨2,0x11e890ae53d3ea0,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0xe82f79423e08a0,0x110101011002,[.raw 2 0x35ddd7f 8 0x136020135020104]⟩,⟨2,0xd74839dd3c28a0,0x1010010201110,[.raw 2 0x1df7f57 11 0x12d02192c012b012a1907]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2274.length) := [(0xda0ea2012c356c0,1,13),(0x88ea70ca28b20d0,1,14),(0x1a4259b5abbc3b0,1,17),(0x9078f5b36d4720,1,19),(0x9078f5b36d4720,1,32),(0x13da460af6ec7400,1,35),(0x1692e66409131d0,1,45),(0x159d95945bf1c60,1,55),(0x16a9d3d790298,13,46),(0xa7ca9d3a9cd688,13,47),(0x3aecb8e8b4ea1f0,14,48),(0x79a14aaf3905700,16,35),(0xfa4a35bb8eda0,16,43),(0x503ba57bdfd3432,17,59),(0x489f22c554e9a88,18,47),(0x71d5cc378671cb0,22,46),(0x24158b305418170,22,59),(0x315d6a1198571a,23,59),(0x1b87a1eddcc8640,24,35),(0x42d2cd17272820,24,43),(0x6102f220d9b1a30,24,44),(0xfa7f2c90236a0e0,24,45),(0x3c199acdf0c4d70,24,48),(0x1c548391eb91fc0,24,52),(0x1baafce6dc16c0,25,29),(0x2205397ee417160,25,46),(0x5ea535cc5e51d38,25,47),(0x6a41606e4f0810,25,48),(0x9fa5d73acba870,26,46),(0x21c748a4d3ef200,26,47),(0xf63d4df2835378,26,48),(0x138c87c2060812a,26,59),(0xe844fbef518c00,29,43),(0xbdbfa767e7b3848,29,44),(0x113c0c5920a8b100,29,45),(0xfca8da4639dde50,29,48),(0x2fe47c0387a9e0,29,55),(0xc0d57cd17eb9538,29,58),(0x13e279ae80526798,30,47),(0x93e79315ff4474,32,59),(0xe4c2049e664ed30,35,46),(0x203cbcb85f6e61e0,35,55),(0x7c414a7d1c5c020,36,58),(0x943a49e7775b7,38,59),(0xd524bb7951a7050,39,39),(0x83c5ea1b24028a0,39,55),(0x758a36098e3ca4,40,47),(0x97cc3c23eedc4,41,46),(0x5501c4df18f4e8,43,44),(0xafcffee6c663f4,43,46),(0x1d5458afee39710,43,47),(0x6d65032d48ef10,43,52),(0x56c12184054840,43,55),(0x182c09e3a4b628,43,58),(0x159824b0e4e4a6a,43,59),(0x5cab8cc63d83764,44,44),(0xeb0bc1a6fa74ff4,44,55),(0x27e39777fc21d4c,44,59),(0x4110ad07b264f10,45,45),(0x2449a997efafd2c,45,46),(0x167ed4ff3f7d34f0,45,57),(0x2d12ed6c08de82c,45,58),(0x195497cb7d494e24,45,59),(0x1b81eef80be71b04,46,55),(0xaa13e68d4c706ec,46,57),(0x18c3f256bcf4d8b4,47,55),(0x2209f2b46c7c6dcc,47,57),(0xac5363c5ff2d61c,48,53),(0x41532e2a9fb6f80,51,56),(0xc73fbe528958e70,52,52),(0x54cf44a24ac28d0,52,55),(0x16a5e4f0fdc1e550,52,58),(0x14521d56acdfdb54,54,58),(0xcd3064bf9c523a0,55,56),(0x151f3386a46202cc,55,58),(0x10ecb0cc3e584eaa,55,59),(0x6628f5d7d81cba3,57,59),(0x854bf9f39cb05cb,58,59),(0x155f0f01eb165f1,59,59)]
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
theorem conclusion : AffineWireTree.Solves t2274 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2274

namespace W113Vega13.C08.N2276
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2276
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2276.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 24 → CachedRows.Data := ![⟨2,0x8ff0ea20951ceb4,0x1000100121100,[.raw 2 0x1fdf75f 21 0x12f0214391437012b0f27021e081b0214100d3c11]⟩,⟨2,0x25e06f96755a556,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12f020132020904]⟩,⟨2,0x2a9a80ba4fefe12,0x1200100110100,[.raw 2 0x1fdf5df 10 0x1330130012f06013a02]⟩,⟨2,0x29ce6ca92dd04fe,0x2000100111100,[.raw 2 0x3fdf55f 10 0x12f020133012e012c06]⟩,⟨2,0xa08044a68b054a,0x2110010001111,[.raw 2 0x35f7f55 12 0x1330203040130012f012e06]⟩,⟨2,0x6ce38826ae1c68a,0x2110010000111,[.raw 2 0x35f7fd5 10 0x13302012f012e012c06]⟩,⟨2,0x19fad11409fb466,0x110012001111,[.raw 2 0x35f7f55 12 0x1320203040130012f012e06]⟩,⟨2,0x35201b8ab2c2d0a,0x1001100111200,[.raw 2 0x1f5f57f 8 0x12f020904013202]⟩,⟨2,0x5a502d9d2ec8b92,0x110012000111,[.raw 2 0x35f7fd5 10 0x13202012f012e012c06]⟩,⟨2,0x150dc8ec466ff90,0x1210010000111,[.raw 2 0x1df7fd5 6 0x13302012c02]⟩,⟨2,0x1a9a0c96889ce98,0x1001102111000,[.raw 2 0x1f5f57f 10 0x12f012e012c06013202]⟩,⟨2,0xdc133d6a7ad7e8,0x201101111000,[.raw 2 0x3f5d57f 6 0x12c02013302]⟩,⟨2,0xc3a12672c46618,0x1001102110000,[.raw 2 0x1f5f5ff 12 0x130012f012e060132020304]⟩,⟨2,0x337451c04fa2c52,0x110211000011,[.raw 2 0x35f5ff5 8 0x13402012f020904]⟩,⟨2,0x4399afd473e4dd4,0x1020110101100,[.raw 2 0x1fd775f 8 0x13102013c020904]⟩,⟨2,0x68f4ba19b96f082,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0x3a4ad47c3bc1e7e,0x121001010011,[.raw 2 0x377ddf5 8 0x13c020904013102]⟩,⟨2,0x5e4e415f50437fe,0x1001001210001,[.raw 2 0x1f7ddfd 18 0x13c0135012f012e012c0a0133012c012706]⟩,⟨2,0x2e0aecd12b794e2,0x1001001211001,[.raw 2 0x1f7dd7d 20 0x13c0135012f012e012c02030c01330130012706]⟩,⟨2,0x18f012ecfce8b2,0x110110200110,[.raw 2 0x35d7fd7 20 0x1330130012706013c0135012f012e012c02030c]⟩,⟨2,0x1118c910e3a32a,0x110110201110,[.raw 2 0x35d7f57 18 0x133012c012706013c0135012f012e012c0a]⟩,⟨2,0x2672c382ec24c54,0x120001010011,[.raw 2 0x37fddf5 8 0x13c020131020904]⟩,⟨2,0x229a5f6eb736104,0x110001020011,[.raw 2 0x35fdff5 26 0x13c02012a02290128022614210a1f1e1a66180a140a11029815]⟩,⟨2,0x1c2db4cb71ef156,0x110001021011,[.raw 2 0x35fdf75 28 0x13c0203044b3b32354b334b30012b022a032901260a1a641801fa15]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2276.length) := [(0x6944ec9d602fdd0,1,13),(0x6944ec9d602fdd0,1,18),(0x132406f2639f356,3,43),(0x3a4db2c6790f30,12,53),(0x3290cbf90259d8de,13,47),(0x9f247ebbbb52a9e,13,53),(0x2ad7bc0c78e28c3e,13,58),(0xc695e1077770f50,13,60),(0x5a498a51d8cbff4,14,53),(0x318144b752763d64,16,34),(0x37935f0f30bfb3a,16,45),(0x204aaf416209b2cc,16,60),(0x4fc826f67d96df4,17,47),(0xdcce5ede0e129ac,18,44),(0x24c5614254a3a1ba,18,47),(0x27e6ef12012dbaac,18,53),(0x358ad40219394464,18,60),(0x213d1b35912d3c38,19,44),(0x682c4286106a154,20,34),(0x58a798962282d10,20,45),(0xcc9ec39681fc6ba,22,60),(0x3d10ef19865bf568,24,34),(0x7a2fa83a2063e46,24,39),(0x9066bd5b8daa1fc,24,45),(0x93d0667db56aa6,24,55),(0x13e1942e14d7eed6,24,60),(0x435f4fc0e16650,25,29),(0x25299be3571ffb24,25,46),(0xa25948daf14004,25,48),(0x90cde68ad0216b0,27,48),(0x61e34fdb33604e8,29,35),(0x3e790a98b8deab8,29,39),(0x1fbf98c138af566,29,44),(0x1114a27ae4949612,29,53),(0x1d18ea4b33dca502,29,58),(0x38a95adc0ac635cc,29,60),(0x3de03e058a7d1e0,31,31),(0x4b68d77efeec14a,31,44),(0x9845f66b981a58,33,58),(0x23cf76663bdc3c4,34,43),(0x29ddefd67c460cd6,34,45),(0x90a83fd20344c84,36,43),(0x41cb13e25c1dea2,39,39),(0x3327c521a17a1579,39,52),(0x35e5d9671ab84,40,43),(0x24a14b7482a7023,40,58),(0x10d7d3f0385994,40,60),(0x2e049249cabda0,41,60),(0x16f83d6756041fa,42,48),(0x486d66b7b9f121,42,60),(0x1b9033db7f185e,43,43),(0x4ec8775da03071e,43,44),(0x5fa5e09418eb0b3,43,46),(0x8ea9fbeea7d5b9,43,47),(0x35ebf2b707f0046,43,55),(0x24441858a91423,43,60),(0x1abc80b47ac961b7,44,46),(0x25b91d4408efdce0,46,53),(0x480a5b9d021d07c,48,52),(0x1ad431d5a4a22df4,48,59),(0x31d184ee9f0e8871,51,51),(0x236f0be142f375cf,51,53),(0x5bf85a40471ca87d,51,60),(0xad71bca2dc7c910,52,52),(0x3b282705af793b2,52,54)]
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
theorem conclusion : AffineWireTree.Solves t2276 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2276

namespace W113Vega13.C08.N2280
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2280
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2280.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 22 → CachedRows.Data := ![⟨2,0x343fffb03b83d1cc41d04a4,0x1001102111000,[.raw 2 0x1f5f57f 10 0x12f012e012c06013202]⟩,⟨2,0x5c5200edf159e6318591336,0x1001102110000,[.raw 2 0x1f5f5ff 14 0x130012f012e06013a0132012f06]⟩,⟨2,0x7882112ac5e2a814323e95e,0x2110010000111,[.raw 2 0x35f7fd5 10 0x13302012f012e012c06]⟩,⟨2,0x9f8a5bc3171867f2495cfc8,0x1210010000111,[.raw 2 0x1df7fd5 6 0x13302012c02]⟩,⟨2,0x3958a59b41f63ef2ac24da4,0x1100100111200,[.raw 2 0x17df57f 14 0x133012f012c06013b013a013506]⟩,⟨2,0x887038b4feb81189cb8c02e,0x1001100111200,[.raw 2 0x1f5f57f 8 0x12f020904013202]⟩,⟨2,0x677cae0f7d7e917ad1dcb38,0x2000100111100,[.raw 2 0x3fdf55f 15 0x12f02013a01330130012e020c020b]⟩,⟨2,0x2b8396356e261a1e64e1374,0x1000100121100,[.raw 2 0x1fdf75f 21 0x12f0214391437012b0f27021e081b0214100d3c11]⟩,⟨2,0x4847cea267f50e5122756cc,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12f020132020904]⟩,⟨2,0x16f0c2625d4530f231faadc,0x110012000111,[.raw 2 0x35f7fd5 10 0x13202012f012e012c06]⟩,⟨2,0x19245937009be178afa38ea,0x110012001111,[.raw 2 0x35f7f55 14 0x13a0132012f060130012f012e06]⟩,⟨2,0x53726d209942ddad437aff0,0x2011011000011,[.raw 2 0x3d75ff5 10 0x12e020133012f012c06]⟩,⟨2,0x2543767757bb3161f23d81c,0x1001010120110,[.raw 2 0x1f777d7 18 0x13f013b013a013701350133012f0e013602]⟩,⟨2,0x17b8abd28de3e96c3067bce,0x1001010100112,[.raw 2 0x1f777d7 10 0x13f0135013206013602]⟩,⟨2,0x5c14d94ab17ee1e12a499f0,0x1001010120001,[.raw 2 0x1f777fd 14 0x13e02013b013a0133012f012c0a]⟩,⟨2,0xbfbf8dffa2f9413fc2d178,0x100102111100,[.raw 2 0x37df55f 10 0x132012f012c06012e02]⟩,⟨2,0x764f6eddd36bcb6e7104d6,0x110101021001,[.raw 2 0x35ddf7d 18 0x13602013f013b013a013701350133012f0e]⟩,⟨2,0x702470dfcc567706c94d43c,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0x16599e3ead4cea414659d5e,0x1010010201111,[.raw 2 0x1df7f55 23 0x2932d082b032a281f28160a1528120a1002ac11013002]⟩,⟨2,0x959ca57c6af38a2eebdb72,0x1010010201110,[.raw 2 0x1df7f57 11 0x12d02192c012b012a1907]⟩,⟨2,0x2eb25879047479ec25beb34,0x1001010110002,[.raw 2 0x1f775ff 10 0x13e02013a0138012f06]⟩,⟨2,0x1c3d58f9766f60d5ada34f6,0x1001010210001,[.raw 2 0x1f77dfd 10 0x13e020138012d012c06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2280.length) := [(0x15ab8c62865d52992d156cf4,13,35),(0x2cac703906a30f1630fd35a,13,58),(0x2058ffbf7fafc1531f4056a,13,63),(0xb9ec8c55fa00bf7231e80bc,14,45),(0x2861ff6b35133c7155a73d8,14,58),(0x46f92e9cbf0ca6cade7b184,15,63),(0x1033579d606b0b17944dcdc,16,43),(0xb01f734c3d4ae9507965548,17,47),(0xb0bc4237e4823f5f7a0f688,17,63),(0x975888f5c006f37b95e3258,18,55),(0x43ebd53f873487a08cf2238,19,63),(0x135160bf6f56fdd071174fbe,20,45),(0x142afae78997a24cbe1c891a,20,55),(0x12adc2268c8eb673501c591a,22,46),(0x846e1123048d6a306432750,22,55),(0x6ceca2b284900ff66ef4aa,24,43),(0x2319d21ef60d175ac8d504ba,24,45),(0x996de33f666cf50cb248114,24,47),(0x5968ffc2741329411a7f662,24,53),(0x1a40987ab96461bcc2d44024,25,46),(0x188b02c6f3b506f6be7c25fa,25,47),(0x1d4c271c96b8b15dcfc7080,25,53),(0x2f27f9ab883ef7435691646,25,60),(0x1a74008aa5bf4204609b47c,25,63),(0xb9e13a664bdb454d3e0a846,26,51),(0x2ad27616af48d61d5a172684,26,63),(0xab36ee0ca0a09ef55f93cf8,27,52),(0xf0ca43289e6fe972239452,28,55),(0x21940abc808a2273777b04,29,29),(0x1485a394f70b923ba37736c,29,30),(0x4bc1bf93f7d71dfab902d80,29,32),(0x1a6ad3c101fb2159e5188194,29,35),(0xe4f1c0964884160826484ec,29,39),(0x14adf33018e43f743e7d0bc,31,31),(0x7396d02663548ff0928bdaa,31,47),(0xef8cc9de5bfbca2971f75d0,31,52),(0x60d7773bcb289572d094d38,32,48),(0x1e543e59e59bade3371ffafa,32,63),(0x4d995d847e89b30a1ddaaec,35,38),(0x6015d94108bb8b179d0282,38,52),(0x242804f8190bd8f4be820f7e,39,39),(0xdbe32e124443fe6d5560885,39,48),(0x4d2ecaea849891061e1ee282,39,49),(0x11ef73d179e20e9e6481320c,39,52),(0x581b797a57c4334163d4f0,40,43),(0x185154b48ec75c5f7ac9ce4,40,45),(0x6ee44cd4ffd95efa5a5f8,40,46),(0xb23cb1e6e48c97c4fea0b5,40,52),(0x30e4e9777fa7e2ab091047,40,53),(0x18db1bb2ad3b0f243fdac15,40,58),(0x2ff0a778a7dbf862eae245f,41,63),(0x43b0a7b54ae545b8e6918a0,42,55),(0x6b43af4b36e0fef167e1d,43,43),(0x512670385003fac48077ca,43,46),(0x56d30b5da3b42d28a46a33,43,49),(0x5ccd3b4ff8891bfd2e3fbf,43,51),(0x2fc8e0c6b0acc541cb3ef47,43,52),(0x2e12961955afc041550a93c,43,55),(0x32dfb8ace701cebd551b2e6,43,63),(0x2ad5deeeea842414bf465c73,45,51),(0x1e72636f558e70fda4ae85e4,46,46),(0x95fff1dcd424863d1b2cf24,46,53),(0x15d20782b9d3625352ec967,47,61),(0x3f432208bd4beb299837d611,51,51),(0x1ec5c423639654ba1f352c,52,52),(0x999765d41c8187c420e9bdb,52,59),(0x6d3687f7f1d89d1bbdae94d,53,55),(0x6298a541f67bb7f45123d4b,53,62),(0x187d8d11629652415059c507,55,60),(0xf5f3fcdc28b8ad802cebf1a,57,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 115
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t2280 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2280

namespace W113Vega13.C08.N2282
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2282
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2282.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,54937,0x1001102111000,[.raw 2 0x1f5f57f 10 0x12f012e012c06013202]⟩,⟨2,30326,0x1001100111200,[.raw 2 0x1f5f57f 8 0x12f020904013202]⟩,⟨2,25621,0x2000100111100,[.raw 2 0x3fdf55f 8 0x12f02012e020b04]⟩,⟨2,36414,0x1000200111100,[.raw 2 0x1fff55f 35 0x12f02193e04f13c04bf3a323705a3341933192e022a122902981d01c81b0a140e8819]⟩,⟨2,0x2425b,0x1000100121100,[.raw 2 0x1fdf75f 21 0x12f0214391437012b0f27021e081b0214100d3c11]⟩,⟨2,93433,0x2110010000111,[.raw 2 0x35f7fd5 10 0x13302012f012e012c06]⟩,⟨2,38057,0x110011000211,[.raw 2 0x35f5ff5 8 0x13202012f020904]⟩,⟨2,10710,0x110012000111,[.raw 2 0x35f7fd5 10 0x13202012f012e012c06]⟩,⟨2,45857,0x110012001111,[.raw 2 0x35f7f55 12 0x1320203040130012f012e06]⟩,⟨2,11155,0x1001010100112,[.raw 2 0x1f777d7 10 0x1400135012d06013602]⟩,⟨2,36799,0x101201010011,[.raw 2 0x377ddf5 6 0x14002013102]⟩,⟨2,0x2172f,0x101101010021,[.raw 2 0x375ddfd 6 0x14002012d02]⟩,⟨2,21350,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,44512,0x1000110120100,[.raw 2 0x1fd77df 19 0x13e013c013b01370133012f0224020f013902]⟩,⟨2,17252,0x1010010101120,[.raw 2 0x1df775f 6 0x12d02014002]⟩,⟨2,98303,0x1010010201110,[.raw 2 0x1df7f57 11 0x12d02192c012b012a1907]⟩,⟨2,36266,0x1001010120001,[.raw 2 0x1f777fd 10 0x13e02013b020b020306]⟩,⟨2,0x1bd18,0x1001010110002,[.raw 2 0x1f775ff 8 0x13e020138020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2282.length) := [(2736,0,0),(7189,0,1),(7739,0,2),(6641,0,3),(5735,0,4),(6385,0,5),(6602,0,6),(6141,0,7),(7291,0,8),(6043,0,9),(7469,0,10),(7378,0,11),(6059,0,12),(2765,1,1),(6174,1,2),(6600,1,3),(6834,1,4),(6359,1,5),(6533,1,6),(7122,1,7),(6753,1,8),(6016,1,9),(6670,1,10),(6365,1,11),(5980,1,12),(0xea58e,1,34),(0x1c9c45,1,46),(0xe210e,1,48),(0x125e8f,1,60),(3039,2,2),(6554,2,3),(7394,2,4),(6409,2,5),(6305,2,6),(6514,2,7),(6239,2,8),(5924,2,9),(6142,2,10),(6927,2,11),(6742,2,12),(3269,3,3),(6654,3,4),(6533,3,5),(6581,3,6),(6536,3,7),(6555,3,8),(6568,3,9),(6564,3,10),(6577,3,11),(6556,3,12),(2360,3,32),(1842,3,38),(74198,3,40),(0xe1bf3,3,46),(0x3696a,3,61),(2794,4,4),(6564,4,5),(6711,4,6),(6994,4,7),(6904,4,8),(6710,4,9),(6796,4,10),(6293,4,11),(6736,4,12),(3344,5,5),(6947,5,6),(6823,5,7),(6666,5,8),(7310,5,9),(6173,5,10),(6018,5,11),(6623,5,12),(3198,6,6),(6377,6,7),(5747,6,8),(6595,6,9),(7039,6,10),(6552,6,11),(7015,6,12),(99910,6,58),(2782,7,7),(6793,7,8),(6680,7,9),(7136,7,10),(7079,7,11),(5908,7,12),(2964,8,8),(5882,8,9),(6929,8,10),(6540,8,11),(6803,8,12),(3746,9,9),(7272,9,10),(5425,9,11),(6380,9,12),(2351,10,10),(6289,10,11),(7306,10,12),(3649,11,11),(7179,11,12),(2885,12,12),(56573,12,43),(0x47425,13,58),(55334,14,46),(91088,16,31),(0x60e3b,16,35),(11244,16,43),(13998,16,56),(0x25577,16,59),(0x80669,17,47),(855,18,43),(0x2108f,18,55),(10509,22,58),(0x6835c,24,35),(0x340dc,25,47),(0x2ecc4,28,47),(13401,29,43),(0x43a20,29,45),(96490,29,47),(15729,29,52),(60908,29,59),(99187,29,64),(0x356ba,32,58),(822,33,58),(1507,34,43),(0x8dabf,34,45),(0x2b1467,34,55),(0x20e3a2,35,46),(0x1683f0,35,47),(0x186cae,35,51),(0xc0c1e,35,58),(0x11193b,35,61),(0xc31d3,36,55),(0x19640,36,64),(32948,43,44),(33365,43,46),(12203,43,48),(20700,43,60),(4613,43,62),(32113,43,64),(0x407cd,44,45),(0xef3ed,44,55),(0x9ebe5,45,60),(0x3b251,46,46),(0x1bc19c,46,55),(0x9e8bd,46,64),(0xe2d9a,47,55),(0xaa031,48,55),(0xab880,48,64),(0x7b163,53,55),(0xed5c3,54,64),(0xe8051,55,56),(76826,57,58),(70379,58,63)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(26155,![0,1,1,0,0,0,2,-3,-3,0,0,3,4]),(177,![2,-6,-12,0,2,-2,-17,25,28,2,5,-34,-40]),(20910,![0,3,-1,0,1,4,-3,-2,-3,4,0,-2,-1]),(13409,![3,0,-1,0,0,0,0,3,-1,1,-4,-2,3]),(529,![28,-5,-13,0,1,-4,2,30,-12,13,-40,-24,32]),(13011,![0,4,0,0,1,1,-1,-3,-4,1,0,2,4]),(805,![4,40,-4,0,14,14,-15,-33,-36,5,1,21,37]),(1845,![13,7,16,0,-2,-17,-9,-4,15,-40,5,34,-7]),(667,![40,-39,-39,0,39,10,-26,4,-33,-27,21,-11,-15]),(520,![18,-1,-20,0,30,-9,18,-21,23,19,-40,17,-13])]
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
theorem conclusion : AffineWireTree.Solves t2282 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2282

namespace W113Vega13.C08.N2283
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2283
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2283.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,20877,0x1001100111200,[.raw 2 0x1f5f57f 8 0x12f020904013202]⟩,⟨2,34417,0x110011000211,[.raw 2 0x35f5ff5 8 0x13202012f020904]⟩,⟨2,50946,0x1001102110000,[.raw 2 0x1f5f5ff 12 0x130012f012e060132020304]⟩,⟨2,0x22108,0x2110010000111,[.raw 2 0x35f7fd5 10 0x13302012f012e012c06]⟩,⟨2,98136,0x1000100121100,[.raw 2 0x1fdf75f 21 0x12f0214391437012b0f27021e081b0214100d3c11]⟩,⟨2,33371,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12f020132020904]⟩,⟨2,69720,0x2000100111100,[.raw 2 0x3fdf55f 8 0x12f02012e020b04]⟩,⟨2,29955,0x110012000111,[.raw 2 0x35f7fd5 10 0x13202012f012e012c06]⟩,⟨2,6516,0x110012001111,[.raw 2 0x35f7f55 12 0x1320203040130012f012e06]⟩,⟨2,67329,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0x1ba09,0x121101010001,[.raw 2 0x375ddfd 19 0x1940193f193c012b0128281d0a114b0f012d02]⟩,⟨2,24783,0x121101010011,[.raw 2 0x375ddf5 23 0x1290a21201d051c051b051a05140511050d6913014002]⟩,⟨2,64329,0x1000110120100,[.raw 2 0x1fd77df 19 0x13e013c013b01370133012f0224020f013902]⟩,⟨2,40067,0x1001010120001,[.raw 2 0x1f777fd 10 0x13e02013b020b020306]⟩,⟨2,87544,0x1020010101110,[.raw 2 0x1ff7757 19 0x12d021940193f193c012b0128281d0a114b0f]⟩,⟨2,0x1c282,0x1001010110002,[.raw 2 0x1f775ff 8 0x13e020138020304]⟩,⟨2,3992,0x1001010111002,[.raw 2 0x1f7757f 8 0x13e020304013802]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2283.length) := [(606,0,0),(4370,0,1),(3527,0,2),(3033,0,3),(2415,0,4),(3961,0,5),(3298,0,6),(2412,0,7),(3327,0,8),(4058,0,9),(3316,0,10),(3093,0,11),(2488,0,12),(764,1,1),(2618,1,2),(2989,1,3),(3097,1,4),(2193,1,5),(3234,1,6),(3896,1,7),(3169,1,8),(2691,1,9),(2269,1,10),(2538,1,11),(3292,1,12),(0x113cf4,1,16),(0x3d4b1,1,18),(0x528b7,1,19),(46949,1,25),(0x298952,1,46),(0x2e2fd5,1,48),(0x330e5,1,53),(0x245f61,1,64),(975,2,2),(2994,2,3),(3480,2,4),(3847,2,5),(2471,2,6),(3561,2,7),(2508,2,8),(2676,2,9),(2713,2,10),(3034,2,11),(3025,2,12),(1481,3,3),(3046,3,4),(3023,3,5),(3021,3,6),(2975,3,7),(3042,3,8),(3028,3,9),(3003,3,10),(2994,3,11),(3027,3,12),(34287,3,40),(1362,4,4),(2599,4,5),(3535,4,6),(3105,4,7),(3793,4,8),(3087,4,9),(2927,4,10),(2892,4,11),(2695,4,12),(958,5,5),(3425,5,6),(2542,5,7),(2753,5,8),(3667,5,9),(2593,5,10),(2708,5,11),(3978,5,12),(1164,6,6),(3110,6,7),(2675,6,8),(1598,6,9),(3478,6,10),(4057,6,11),(2706,6,12),(1023,7,7),(2869,7,8),(3159,7,9),(3794,7,10),(2967,7,11),(3324,7,12),(1251,8,8),(2691,8,9),(3406,8,10),(2599,8,11),(3285,8,12),(1295,9,9),(3145,9,10),(3352,9,11),(2301,9,12),(1240,10,10),(2325,10,11),(2994,10,12),(1652,11,11),(4133,11,12),(1137,12,12),(64768,14,58),(0x23dac,16,35),(92699,16,36),(20109,16,43),(17774,16,47),(0x5a5fe,16,56),(0x361ab,18,55),(9481,21,47),(73672,22,47),(0x4498f,23,47),(60620,23,58),(0x43319,24,35),(0x29985,25,46),(0x789e0,25,47),(19730,29,31),(0x80d90,29,35),(17173,29,43),(85843,29,58),(0x26ca9,29,59),(0x3f286,30,47),(35920,34,43),(0x32ccc,34,45),(0x259d6c,34,55),(0x170002,34,64),(0x14f77c,35,46),(0x7df52,35,47),(0x13eb80,35,51),(0x1da8b6,35,61),(22733,36,43),(0x51b66,36,51),(0x17b2bf,36,55),(0x88bf8,36,64),(0x1f03c,39,64),(33302,43,44),(78329,43,46),(5966,43,48),(6866,43,52),(10662,43,60),(0xafc78,44,55),(0x1b275,45,46),(0xa8d3c,45,60),(0x38ea9,46,53),(0x12bbfb,46,55),(0xf6688,46,58),(59731,46,59),(0x3fd5c,48,55),(0x61e64,48,59),(0xe5a62,48,64),(0x8f653,52,58),(0x478eb,52,59),(0xb33b1,53,55),(0x31cd8,54,58),(0xb9dd4,55,56),(23993,58,59),(29294,58,61),(0x1defa,58,63),(0x6ab2c,59,60),(62375,60,64)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(316,![0,0,14,0,-1,-8,20,-21,-21,-13,-4,40,38]),(297,![12,0,-9,0,-5,38,-21,-13,-34,40,-11,-4,13]),(4524,![15,0,-19,0,40,-10,12,-32,14,16,-21,14,-22]),(986,![10,8,-11,0,15,11,-10,-21,-40,15,4,-1,31]),(345,![28,-17,-40,0,16,33,-39,32,-7,-25,-5,2,-26]),(1745,![16,6,17,0,6,-21,-16,-20,-3,-40,24,31,0]),(398,![39,-40,0,0,3,-36,14,12,-2,-4,-19,-13,24])]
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
theorem conclusion : AffineWireTree.Solves t2283 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2283

namespace W113Vega13.C08.N2284
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2284
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2284.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0xe2f5288f7757aff1d4048,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0x7da43d40588983fbdf88,0x101121010001,[.raw 2 0x375ddfd 29 0x373e233d5a3c2d373c3414332d30142e052b0e1d0a18060e6919012d02]⟩,⟨2,0x6fbc9a9c30caff35d41f0,0x1010010201110,[.raw 2 0x1df7f57 11 0x12d02192c012b012a1907]⟩,⟨2,0x7463d0c050ae936946a68,0x2110010000111,[.raw 2 0x35f7fd5 10 0x13302012f012e012c06]⟩,⟨2,0x3e8a8a5bef0c173348e00,0x1210010000111,[.raw 2 0x1df7fd5 6 0x13302012c02]⟩,⟨2,0x216dbc8898c6762c213d8,0x1110010000112,[.raw 2 0x15f7fd7 27 0x13302283e2835142f3c2e502c032b1e270a240a2204120a033717]⟩,⟨2,0x7cc10193b6b8f1ba68f30,0x1100100111200,[.raw 2 0x17df57f 14 0x133012f012c06013b013a013506]⟩,⟨2,0xaac69a155082b3994498,0x2100100111100,[.raw 2 0x37df55f 10 0x133012f012c06012e02]⟩,⟨2,0x35d5dbe70b64f61adf58,0x110101011002,[.raw 2 0x35ddd7f 8 0x136020135020104]⟩,⟨2,0x821779ced48543dc4d650,0x1000100121100,[.raw 2 0x1fdf75f 21 0x12f0214391437012b0f27021e081b0214100d3c11]⟩,⟨2,0x37679c85c74cd547869d8,0x2011011000011,[.raw 2 0x3d75ff5 10 0x12e020133012f012c06]⟩,⟨2,0x67d4ef426b5829f859868,0x110201010011,[.raw 2 0x35fddf5 11 0x193e012b01291907013c02]⟩,⟨2,0x5c3b4509c54d14d110200,0x1001210101100,[.raw 2 0x1f7775f 11 0x13c02193e012b01291907]⟩,⟨2,0x51eaf54f9b0076d9ba8c0,0x110101001210,[.raw 2 0x35ddf77 25 0x13e024b3b02ac354b334b300b2b022a03290b266e1a03f413]⟩,⟨2,0x788e7a891b28baef8c20,0x1001010110201,[.raw 2 0x1f775fd 25 0x4b3b02ac354b334b300b2b022a03290b266e1a03f413013e02]⟩,⟨2,0xfd03c4c5312f0b80cce8,0x1001012110001,[.raw 2 0x1f775fd 26 0x1937019635192f192e062b062805266e1902ac0603c213013e02]⟩,⟨2,0x4cebddbb470ac00ff3280,0x1001210110001,[.raw 2 0x1f775fd 11 0x193c012b01291907013e02]⟩,⟨2,0x5d9823ffa8a6f2c682a60,0x110210001111,[.raw 2 0x35f7f55 36 0x1af3e01b93c7d3a14371e343c330f2b142728220c1d1a1b48100284190130012f012e06]⟩,⟨2,0x4c8a9275ad4de950668c8,0x120100101110,[.raw 2 0x37df757 13 0x13e022204192e012b01261907]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2284.length) := [(0x9e8acb1fe34d3cfa94c88,14,58),(0x1649f5d889be6a49bcee48,14,61),(0x5859e2b78b5ddf2143c20,15,55),(0x23ce0d967b17a6d3fb958,16,39),(0x485ce37b3265c440ab770,16,43),(0x80feb4e7296f8502d99e0,16,45),(0x4bf4f94122849e4700598,16,50),(0x1b6b7c058d3a87ee73feb0,16,51),(0x11f400e603bd2b86d92448,16,55),(0x29fdb9a7b81b57648c0178,16,62),(0x240cfd7ce7a5bcd367b538,17,47),(0x3c3935e2531872fe28f40,17,48),(0x7ca5e1bab58b0afa1630,18,25),(0xca90701904869219e9a,18,43),(0x155d04460709eb79d0c690,18,48),(0x130d415751bf87e4a542f0,18,55),(0xc8b6f28371e73e96148b0,18,61),(0x85b7daa8ebdfd1c1886d8,18,62),(0x8731011603b2b66a2142,19,43),(0x81908ff975d99519339c0,19,51),(0x8c510766adf3f9eab27b0,19,53),(0x7610cc3e10f8867ff6158,19,55),(0x61b90b3fdaedc3dcfd588,19,61),(0x4eb42d137d63b0763a3e78,20,45),(0x1c88bafef0be7cdc0cd520,20,55),(0x8ac1c28409db33e5f0050,22,46),(0x1b6fbc41faa37d6d3108,22,55),(0x91fc58c889f332a896688,22,58),(0x9ca472056fb158f1ed5e8,23,48),(0x1ce412adb9e6f538c8e558,24,45),(0x409bcde66060dfe8adb78,24,53),(0x1cfbce0f73de54db671cb8,24,60),(0x19e07b81b6b31e52a4ebe8,25,46),(0xf67eb4a7764bb75c5aee0,25,47),(0xcd94797a4f5981ccabe8,25,53),(0x38409e61562f022d65568,25,61),(0x1953827272aec19dc31ae,26,43),(0x19bfb5911ce2bf440e7130,26,51),(0x42c6f1668f3cf360b13d8,26,55),(0xebaed949751c020d26300,27,52),(0x3d007592931d8822cfc38,28,55),(0x252841db3826afdb670440,29,35),(0x7d9d9e9924f402859f8a,29,43),(0x5b099a55607fc93e37578,29,52),(0x5cb379e6b28e5097f0408,29,53),(0xda3202ebfc865651755c8,30,48),(0xc5e73c40f8e702f853cb8,32,52),(0xe199a48aeaeb2de6d1de,33,43),(0xad203c961666a17a7dc88,33,48),(0x9877cf008bef0b0b0e008,33,55),(0x236c71393860904791d9f8,33,62),(0xea4e727a5b80bb7e9420,38,58),(0x279c188eba7c4167a2a54,38,60),(0xc3ed3b7fd5d5e08206fd8,39,52),(0x8df62ca3e4a0345343a8,40,43),(0x2ca887daf7b24f6a96dfc,40,45),(0x38d8c97605a3d1a66834,40,46),(0x1adbc9bbf63e66686d2d4,40,52),(0x3a9cbf04756d1efab6274,40,58),(0x6aa00149c52b74ab366e4,40,60),(0x3c0e4c04afcec99ed3f14,40,62),(0x13415933abf5e3b6ea73c,41,62),(0xae2358df532f20de84a4,42,48),(0xebad8abb92c9f0d9c59c,42,58),(0x32742d1fd37e047c78d0,42,62),(0x1088bad5a2d2dcb18766,43,43),(0xe0599954c61cd15b9794,43,44),(0xd4b50fdb4401d4a06501,43,55),(0x7b45eda6251cb91d1d9d,43,57),(0xba6720b56fdca8a3d495,43,58),(0x1f46fd7a83807d7742eb5,43,61),(0x94fb512a358abec5dec10,51,51)]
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
theorem conclusion : AffineWireTree.Solves t2284 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2284

namespace W113Vega13.C08.N2285
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2285
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2285.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 25 → CachedRows.Data := ![⟨2,0x21f1f20a09583c4faef1c6,0x2011011000011,[.raw 2 0x3d75ff5 10 0x12e020133012f012c06]⟩,⟨2,0x99f30f3d46a33c62dd38b4,0x2000100111100,[.raw 2 0x3fdf55f 10 0x12f020133012e012c06]⟩,⟨2,0x806bfe282064d2d39be4aa,0x1000100211100,[.raw 2 0x1fdfd5f 32 0x12f02463d01d73a05396437042b072a042901be23161e0a1c16160a1302d919]⟩,⟨2,0x7d6ba48de7716c35f36c2a,0x1000120110100,[.raw 2 0x1fdf5df 29 0x193d323b7d37323564337d2f322e012b012901fa24321801e117013a02]⟩,⟨2,0x10db620b82f35f8fa72880a,0x1000100121100,[.raw 2 0x1fdf75f 21 0x12f0214391437012b0f27021e081b0214100d3c11]⟩,⟨2,0x7b7d78d4ed2f77ff57a64a,0x1100100110200,[.raw 2 0x17df5ff 16 0x1330130012f06013b013a0135020308]⟩,⟨2,0xc8705c4c23ce2db36be95a,0x1020110100100,[.raw 2 0x1fd77df 18 0x13d013c013701360133012f012e0e013902]⟩,⟨2,0x492a0e776d4cc2e85ff088,0x201101110000,[.raw 2 0x3f5d5ff 8 0x130020133020304]⟩,⟨2,0x52474c108ff93cd10d9796,0x1001102111000,[.raw 2 0x1f5f57f 10 0x12f012e012c06013202]⟩,⟨2,0x75502f5b0f686014a41b04,0x2110010000111,[.raw 2 0x35f7fd5 10 0x13302012f012e012c06]⟩,⟨2,0x5a634e0f3fc7c0459ca1c6,0x1110010000112,[.raw 2 0x15f7fd7 25 0x133020f3d0a35052f142e1e2c012b041f021702111e031915]⟩,⟨2,0x3c97363ec8bd9458a75240,0x1110010001211,[.raw 2 0x15f7f75 12 0x133020304013b0135012c06]⟩,⟨2,0x7761631c6ac53aef75b248,0x1210010000111,[.raw 2 0x1df7fd5 6 0x13302012c02]⟩,⟨2,0x2d482c4329fed371ff229a,0x110011000211,[.raw 2 0x35f5ff5 8 0x13202012f020904]⟩,⟨2,0x8000f361d0aefeee78ecc,0x100102111100,[.raw 2 0x37df55f 10 0x132012f012c06012e02]⟩,⟨2,0x125127e285d72ccf864b90e,0x110012000111,[.raw 2 0x35f7fd5 10 0x13202012f012e012c06]⟩,⟨2,0xc026aacddd39aeef46219c,0x120110100100,[.raw 2 0x37d77df 18 0x13d013c0137013601330a0139012f012e06]⟩,⟨2,0x461d440aecbbe871daa854,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0x1090183eaa767245efa86,0x101101211001,[.raw 2 0x375dd7d 34 0x3a92c0b2b062a3c1f0a1c0a1a32163c1203c211013d01370133012f012e012d020d]⟩,⟨2,0x41c2ef1e12a8fb9bb73838,0x120101011001,[.raw 2 0x37ddd7d 19 0x13602013d01370133012f012e012d0409020f]⟩,⟨2,0x5448b894461c3b03cd99e0,0x1021011010001,[.raw 2 0x1f75dfd 17 0x192e012b01261907013d0133012c020308]⟩,⟨2,0x3bbda1ab59fa64411bf1c6,0x121101011001,[.raw 2 0x375dd7d 19 0x136020904013d01370133012f012e012d020d]⟩,⟨2,0x1dbc38283e739d372eae62,0x1001011210001,[.raw 2 0x1f75dfd 32 0x1937019635192f192e062b062805266e1902ac0603c213013d0133012c020308]⟩,⟨2,0x720b772a7f18c2867c1640,0x1001011211001,[.raw 2 0x1f75d7d 31 0xf3a28371435282e372d032b161708120e1128065a037317013d0133012c06]⟩,⟨2,0x3006d5e3fabf3decfb18da,0x110111000012,[.raw 2 0x35d5ff7 10 0x1340201390135012f06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2285.length) := [(0x147df00ab40aa1d7c9cede0,3,41),(0x18c67ae23916902517d4352,13,58),(0x1e89884e9aaba0ed513dba4,14,46),(0x4d65dc967d03e531dee9826,14,51),(0x6c1d8e1d9634522274bda4,16,26),(0x505e89e594082ffabe490e,16,43),(0x329ae60376a307929a61364,16,45),(0xb1c402b4443e0b8cd97dc0,16,61),(0x149240f8ef826d56b98370,17,19),(0x1868ef06cec76cb5c4f27b2,17,48),(0x673cb5e9af17d833284e14,19,19),(0x2c6d85f3ee052bab4b31546,19,47),(0x14c18a2debe7b9b4e0f3c4,19,48),(0x15419cdf3eeae73e15a0cb2,19,55),(0x22ec4a15b31330f339fd178,20,55),(0x174e0592414e23e5ec04a6,20,61),(0x17910e75f70a60a5935bf14,21,60),(0x153da7d3d68bfb9e0957e3a,22,52),(0x15fd107f39ab356e48519b4,22,60),(0x944b3c4723a00cd6a0143c,23,55),(0x91f20f5c99cd6955d6778c,23,60),(0x240bc74971ddb75f6953f6,24,43),(0x332f8359d7dde0109809a1e,24,45),(0x37674c0e74b8164c2594d74,24,61),(0xa52defdc4b5959eb73b02,25,40),(0x1ff72ab7228eb897d77590,25,43),(0x5c33113972f80eca9f5171c,25,46),(0x49ef4fcbb07fa4fbeb0198,25,53),(0xe20f92d8eaef5d5cd719a4,27,52),(0x13b4b2267cee06429eb42ec,27,58),(0x22c8652f71c128079608c14,27,61),(0xcc17ec0f9878fc64fe2908,28,52),(0x4e4083c5f9742d01754f08,29,29),(0x3a1410e78f98926dbcc3c0,29,33),(0x101fac243138e8ebe506bc,29,43),(0x26a219d44c46f9a8160a530,29,44),(0x569866fa959a8a33ff53c8,29,55),(0xee4a5d6b2a875c713ce0d4,29,57),(0x15c503aedb84ad431e02700,30,52),(0x189be87b0b6f3c39bdbc7d0,30,60),(0x291f0268aff45d4ae122dae,30,61),(0x132d2086cb2dba68a8b7b46,31,58),(0x211026316705f8c6bce5cd8,31,61),(0xea1de4072ca7dad94aae44,32,52),(0x518de9dd3cc15be1fbbfc,40,43),(0x34ff38b196cb61991d1129,40,46),(0x65ab344bb2ec26131c3d6,40,53),(0x1d0c327de5b38d6b14ccc7,40,55),(0x2c1aa9c6a104fe1ceba1af,40,58),(0x1be33d4ce581f8affbf291,40,60),(0x2fb200c395726f3fb8e212,40,61),(0x392a149dfccf313d3af79,41,43),(0xd0c7a277e8835ad5920d2,41,47),(0xe089624fb5b8b9c60b92c,41,55),(0x90f8151929ba8be7d06ad8,41,61),(0x2471347ad4207c3db556e2,42,47),(0x16f39c1f959410d37197eb,42,51),(0x76d64964b7978980d437b8,42,55),(0x4553ce8b557c6d4c7801c6,42,61),(0x258650034423964f142c8,43,43),(0x1870125689e5355b32159,43,45),(0x318cbd4f82674a9da65f49,43,46),(0x1cd7ac6cb09bf767f4a33b,43,47),(0x6009922deecbbcf739c6ee,43,52),(0x45f80645f2bf0de5f0472f,43,55),(0x43fe67206ded336f364bc,43,61),(0x4066d4559d12fdf0d88a32,53,53)]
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
theorem conclusion : AffineWireTree.Solves t2285 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2285

namespace W113Vega13.C08.N2286
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2286
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2286.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 22 → CachedRows.Data := ![⟨2,0x16c68e41fa09858d58c,0x2110010000111,[.raw 2 0x35f7fd5 10 0x13302012f012e012c06]⟩,⟨2,0x1009d71c17ffdd56f052,0x1000100121100,[.raw 2 0x1fdf75f 27 0x12f022d37192d012b02210c1f161d06180816040e0e0d14034b17]⟩,⟨2,0xf043296aa9278d1dbf2,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12f020132020904]⟩,⟨2,0x13923faacbb19af2b938,0x2000100111100,[.raw 2 0x3fdf55f 10 0x12f020133012e012c06]⟩,⟨2,0x1d41e6845f69f0f9906,0x2100100110100,[.raw 2 0x37df5df 12 0x1330130012f06012e020304]⟩,⟨2,0x7ca11b7d1aafe51df2c,0x2001101110000,[.raw 2 0x3f5d5ff 12 0x130012f012e060133020304]⟩,⟨2,0x18a34843c7b7f86ea04,0x101102110000,[.raw 2 0x375f5ff 12 0x130020132012f012e020308]⟩,⟨2,0x4405312fea0170a8aba,0x100102110100,[.raw 2 0x37df5df 12 0x1320130012f06012e020304]⟩,⟨2,0x11f08db984d16f5a35c,0x1001102110000,[.raw 2 0x1f5f5ff 12 0x130012f012e060132020304]⟩,⟨2,0x58faa3b840f0355a364,0x1001102111000,[.raw 2 0x1f5f57f 10 0x12f012e012c06013202]⟩,⟨2,0x3cd72ef62814fdfac94,0x1001100111200,[.raw 2 0x1f5f57f 8 0x12f020904013202]⟩,⟨2,0x158af16675b390f6e99a,0x1000210100100,[.raw 2 0x1ff77df 29 0x13902322c01281e210a1f3e1d0a1a0a1614140a12140d01d20301cd17]⟩,⟨2,0x3100867a2a89a64fa38,0x1001210100100,[.raw 2 0x1f777df 10 0x1390209040136020104]⟩,⟨2,0xa41a15d0640eba96984,0x110012000111,[.raw 2 0x35f7fd5 10 0x13202012f012e012c06]⟩,⟨2,0xfaff9f211dc007b4c8a,0x1001010100102,[.raw 2 0x1f777df 8 0x135020136020104]⟩,⟨2,0x568217a3b0d52d7f098,0x1001010100112,[.raw 2 0x1f777d7 8 0x135020104013602]⟩,⟨2,0x14b3174e9da7604ad616,0x1010010200111,[.raw 2 0x1df7fd5 11 0x192d012b012a1907012c02]⟩,⟨2,0x139c3fcc0274338854e,0x110201011001,[.raw 2 0x35fdd7d 10 0x1360201390209020106]⟩,⟨2,0x492725a63344b89810e,0x110201011011,[.raw 2 0x35fdd75 10 0x1360201040139020904]⟩,⟨2,0x4829c5524fa7b1429c8,0x110101011012,[.raw 2 0x35ddd77 8 0x136020104013502]⟩,⟨2,0x46352ecc7d44098d054,0x111021010011,[.raw 2 0x357ddf5 29 0x2d37192d012b02210c1f161d06180816040e0e0d14034b170139020304]⟩,⟨2,0xef0f6643aa90a616c4e,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2286.length) := [(0x2d20ff0e5fcebf4cddf0,1,13),(0x200d44f80e92a341630c,1,17),(0x4517d2568b2ebb273d8c,1,18),(0xf91e31ae7180e0392f4,1,23),(0x1d73a4811c06d66e744,1,31),(0x2bdbd8e4b80888d8f0b4,3,15),(0xffba442b0fef27da098,3,38),(0x9da0cf526ab56e23926,3,40),(0x56ea2d6f741e9a26aa6,3,43),(0x21a3f59515f08fc8524,14,14),(0xb38b3c069a5fcb9d3054,14,35),(0x351fcfce14fc801a48,16,35),(0x6652b12c96fa83d7d84,16,43),(0x3104cf95e91a8f5735c2,16,45),(0x54d4b844591fbd815a4,17,44),(0xd64f2c53b5270bfc94e,17,48),(0x10d645c2dca712812f7e,17,55),(0x4e0bae339d0a23a6c0,18,43),(0x18458d902cc09e3aacb2,18,55),(0x37facb89a1d681464f98,19,47),(0xb72254ef6a85044db68,19,51),(0x50376209ae97c6b3ca40,20,35),(0x22ce00e214d9d1c1fd7a,20,45),(0x8f9c2fa05ebf5b2a470,20,46),(0x20b7493a9af62ccde24,20,55),(0x189daa9efa222037c4ea,21,57),(0x2d61fbd3653569bc770,22,22),(0x12378df17e2b27df1f80,22,35),(0x195f17cb7af60782a1ee,23,55),(0x79b89a751c5aed57474c,24,35),(0xec6d709fa939e7b59f2,24,44),(0x27f3f993f358cd87304e,24,45),(0x5be77ca708e1e3944dac,24,57),(0x8d3dc4889bb6c7305f2,25,51),(0x132270b14cb069aa04f2,26,45),(0x139b1c7eaafaaf72439c,26,46),(0x2d279600a8b4ac24a96,26,57),(0x2d356ce75589b4dc1064,27,57),(0x13a8007b0bd7ab745278,28,29),(0x1b6760202669d8c36e80,29,31),(0x7731380f7d85ced81f0,29,32),(0x40dbb6db3c45c60f1864,29,39),(0xeb0d077039bdd9942be,29,44),(0x2e87e9b75a1177414d0a,29,46),(0xc2a40df0b42bac3f81c,29,55),(0x38ba5c7e4d55d2358408,30,57),(0xae4d6f0d4007ded8628,31,31),(0x6d9378688a4b4acd9d6,32,44),(0x35da18aec9278908308,32,57),(0x1e6dd1447f37d2e92b6a,33,44),(0x314dfc5825f93eaddef6,33,57),(0x84ae19dea3b51da6760,34,43),(0x5d82b4a7a5b7fe91d5a,35,40),(0xdc95a7e9734d4e37600,35,42),(0x949cb379304f3d7a5f1,38,57),(0x6a7873c20692ae0bf454,39,39),(0x7f93e4e141b0245164,40,55),(0x52e29d60bab445f8fc9,41,55),(0x3ee1f74b45c591cc8fd,42,57),(0xa72fa7b2691a85d860,43,43),(0xdf771be292a70dada15,43,44),(0x45ba958b72aa136a864,43,45),(0x10e88cfc7b248ba9d97e,43,46),(0xf18f4819800c411553,43,47),(0x2eeb965848587809962,43,54),(0x7d98bb266cf87c132f2,43,57),(0x5a517af5ebe6295de699,46,46),(0x5c0b18c21c0bdb72b957,50,51),(0x45c4a4741f2a055a740b,51,51)]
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
theorem conclusion : AffineWireTree.Solves t2286 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2286

namespace W113Vega13.C08.N2290
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2290
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2290.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 23 → CachedRows.Data := ![⟨2,0x6d23b3c0f50d8f28c0bbcd,0x1101001010021,[.raw 2 0x177ddfd 6 0x13a02012702]⟩,⟨2,0xe2b0a990a6305ffd6d022,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12f020132020904]⟩,⟨2,0x1c2f3891d4fef0ad5637fe,0x1000100121100,[.raw 2 0x1fdf75f 8 0x12f020139020704]⟩,⟨2,0x15434758bed094e9da7ae,0x2000100111100,[.raw 2 0x3fdf55f 8 0x12f02012e020b04]⟩,⟨2,0x3afe03bed69dcf01f73646,0x1000200111100,[.raw 2 0x1fff55f 8 0x12f020134020904]⟩,⟨2,0xc686b3a8f93de848d5e0a,0x2100100110100,[.raw 2 0x37df5df 12 0x1330130012f06012e020304]⟩,⟨2,0x29923ee7094c70c56f131a,0x1001100111200,[.raw 2 0x1f5f57f 8 0x12f020904013202]⟩,⟨2,0x1297fb4aeb0c7bd3d87fac,0x1001102110000,[.raw 2 0x1f5f5ff 12 0x130012f012e060132020304]⟩,⟨2,0x22f1ef29d9f376f674d0c,0x1001102111000,[.raw 2 0x1f5f57f 10 0x12f012e012c06013202]⟩,⟨2,0x141d2fab045d9f4e9d226c,0x121001010011,[.raw 2 0x377ddf5 6 0x13902013102]⟩,⟨2,0xc709d0e95f3097db12302,0x2001101110000,[.raw 2 0x3f5d5ff 12 0x130012f012e060133020304]⟩,⟨2,0x2e3665a57704834e31233f,0x1101001210001,[.raw 2 0x177ddfd 19 0x33a023602350130012f01250423040f012702]⟩,⟨2,0x131bda4f663b2316454e0c,0x1210010000111,[.raw 2 0x1df7fd5 6 0x13302012c02]⟩,⟨2,0x35c05335da7533c352be6,0x1210010001111,[.raw 2 0x1df7f55 8 0x133020304013002]⟩,⟨2,0x73ffb7f4b1584e25e3164,0x110012000111,[.raw 2 0x35f7fd5 10 0x13202012f012e012c06]⟩,⟨2,0x23b2329ba4e2470893a04c,0x2110010000111,[.raw 2 0x35f7fd5 10 0x13302012f012e012c06]⟩,⟨2,0x3824fa092035dbd614b000,0x110101011002,[.raw 2 0x35ddd7f 8 0x136020135020104]⟩,⟨2,0x673424ba8b6a425d34660,0x1020110101100,[.raw 2 0x1fd775f 6 0x13102013902]⟩,⟨2,0xb88e29e7002355108baa2,0x1010210001111,[.raw 2 0x1df7f55 30 0x69375a2e042b2a1f02192618021704142610020f020e020d01cd19013002]⟩,⟨2,0xaed589fd7a96bf7c76012,0x1001010100112,[.raw 2 0x1f777d7 8 0x135020104013602]⟩,⟨2,0xc0c89ae14d3d22b7bbbce,0x1001010200111,[.raw 2 0x1f77fd5 12 0x13502010401360130012d06]⟩,⟨2,0x8f9b110d57d8982579450,0x10110201110,[.raw 2 0x3dd7f57 19 0x12702033a023602350130012f01250423040f]⟩,⟨2,0x218e0d3b9cbec45505ec,0x110101210010,[.raw 2 0x35dddf7 27 0x193a32344b30192f642d012b0c20161d0219021050150135020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2290.length) := [(0x22d8a8db678f24c64ff0ea,3,38),(0x2574b0d775f0f0bea0cde0,3,40),(0x1138098a1a272037d82fbe,3,41),(0x3468576e69a46cf009b62c,13,35),(0x4c5524d73e99efd0234728,14,35),(0x28d541f87495f656c0924,14,43),(0x2ceb7c1688517403403034,16,16),(0x558dbffebf24c55e4abc40,16,35),(0xe7137f1f0f58e848d2c8c,16,43),(0xa2db9a42cef218f5efc010,16,45),(0xe287c1f65862aa0f54882c,17,58),(0x996bad2d29b8e8e8b542ba,18,45),(0x36ac629ca1942e8931ba7b,20,39),(0x127ac29393d9f17f63fd5aa,20,46),(0x55a6018ba379fd997d5fcc,21,53),(0x73fec41bdb1b8529ca42a,23,39),(0x6a6484db68fcd5042c0c9a,23,48),(0x1affe562cdfe8ba648e34,23,57),(0x402a2ff1f185d6d293f4c0,24,25),(0x7ae902182f42b97e33bddc,24,35),(0x706196111ea0f96fc9d0a,24,43),(0x52ce2e6115b726e9e21462,24,44),(0x6b5fe1d2dc58119272dfdc,24,46),(0xde838732aa42a309a5fb76,24,47),(0x21010508f1157f0b6d6238,24,55),(0x337b7b23eb81f74f89e5f2,25,46),(0x21b37eacecaf0e4261b40c,25,48),(0x744da2765015ff0015409c,25,53),(0xb0a913268199e36eb070d8,25,57),(0x73fec41bdb1b8529ca42a,25,58),(0x1ae51d930615d7209e1b00,26,35),(0x2f054e0392f2ad1cf28dd2,26,46),(0x51dbb40d18378c08311dc0,27,35),(0x1309413924ca71ed1987b6,28,39),(0x13e9cc579418603e62d3aee,29,44),(0x345d053023a5706d3a498c,29,46),(0xfa3993631ddb0d62b74a6,29,53),(0xd6a4d059a3467529e7824e,30,44),(0x2148011f36ed4cdd8759ba,30,52),(0x10619290b710285239c7dc,31,31),(0x1a7752eba58df0e12de1d4,31,57),(0x565ce3f904dba3357215c,32,34),(0x7516a38933f77b6b2625a8,32,53),(0x5988dc70a0b0b16a002a02,33,44),(0x2d821340deb6c2638c7e9,37,43),(0x6b28d524e407203a9a794,38,44),(0x5954356c1ce3bbf503240,39,40),(0x15846b4ac07f741e8080055,39,55),(0x284664993e9452eb2728c,40,43),(0x638181ee3818c8e0b0e6,40,52),(0x76f0983e781dea29b3659,41,44),(0x1447b202de23fe4aead27d,42,48),(0x18296ea724dc18ef278c6e,43,44),(0x774fcf09beb702916a69a,43,46),(0x11b43dc38a92d033afb300,43,52),(0x7b62e361896065f015569,43,53),(0xfd9a89c52c716bddd12b7,43,55),(0x578952bd92aa807d61d524,43,58),(0x3500f99baff2627bfe233d,44,56),(0x197a3926b6b588c65c3413d,45,53),(0x2d94450a4699150f54321e0,45,58),(0x7e58b0f3550db6eb46df7c,46,46),(0x853dfa4e38b1c5e0a756bf,46,57),(0x27b2985bd5238735a63ff32,50,52),(0x8575fb306b2d621a2cfe16,51,51),(0x28e132b6e9b92b9f0d3c96,53,57),(0x7b647817717a7710cf493b,55,57),(0x578938a18125b3a6a4d718,56,56),(0x2cf3b1ba28f5c2aa5e3a0e,58,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 4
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
theorem conclusion : AffineWireTree.Solves t2290 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2290

namespace W113Vega13.C08.N2291
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2291
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2291.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0x2644e,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12f020132020904]⟩,⟨2,89270,0x1000100121100,[.raw 2 0x1fdf75f 8 0x12f020139020704]⟩,⟨2,67812,0x1001102111000,[.raw 2 0x1f5f57f 10 0x12f012e012c06013202]⟩,⟨2,15541,0x1101021010011,[.raw 2 0x177ddf5 10 0x1380133013006013a02]⟩,⟨2,33902,0x1001100111200,[.raw 2 0x1f5f57f 8 0x12f020904013202]⟩,⟨2,37279,0x110011000211,[.raw 2 0x35f5ff5 8 0x13202012f020904]⟩,⟨2,9334,0x110012000111,[.raw 2 0x35f7fd5 10 0x13202012f012e012c06]⟩,⟨2,40937,0x110012001111,[.raw 2 0x35f7f55 12 0x1320203040130012f012e06]⟩,⟨2,9829,0x2110010000111,[.raw 2 0x35f7fd5 10 0x13302012f012e012c06]⟩,⟨2,95789,0x110101011002,[.raw 2 0x35ddd7f 8 0x136020135020104]⟩,⟨2,38874,0x1210010000111,[.raw 2 0x1df7fd5 6 0x13302012c02]⟩,⟨2,44508,0x1010010201111,[.raw 2 0x1df7f55 23 0x2932d082b032a281f28160a1528120a1002ac11013002]⟩,⟨2,29814,0x20110101100,[.raw 2 0x3fd775f 8 0x13a020139020c04]⟩,⟨2,66616,0x10110201100,[.raw 2 0x3dd7f5f 14 0x13a02013801370133023002230a]⟩,⟨2,14528,0x1020110101100,[.raw 2 0x1fd775f 6 0x13102013902]⟩,⟨2,86572,0x1101001210011,[.raw 2 0x177ddf5 14 0x13801370133023002230a013a02]⟩,⟨2,10744,0x1121001010011,[.raw 2 0x177ddf5 8 0x139020c04013a02]⟩,⟨2,52657,0x1001001211011,[.raw 2 0x1f7dd75 16 0x13801370130022308013a0133013006]⟩,⟨2,880,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,64047,0x121001010011,[.raw 2 0x377ddf5 6 0x13902013102]⟩,⟨2,34319,0x110110200100,[.raw 2 0x35d7fdf 16 0x13a0133013006013801370130022308]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2291.length) := [(3058,0,0),(5477,0,1),(5128,0,2),(5483,0,3),(5725,0,4),(5338,0,5),(5544,0,6),(5704,0,7),(5198,0,8),(5382,0,9),(5716,0,10),(5866,0,11),(5416,0,12),(2891,1,1),(5693,1,2),(5525,1,3),(6218,1,4),(5109,1,5),(6165,1,6),(5547,1,7),(5510,1,8),(5648,1,9),(4601,1,10),(5215,1,11),(6208,1,12),(0x4de9b,1,14),(0x6a7b0,1,18),(0x3ea45,1,31),(0x29ec1d,1,46),(0x21752,1,47),(0x1f4df9,1,48),(0xbaa25,1,53),(0x12e5b4,1,55),(0x9f28b,1,56),(2818,2,2),(5606,2,3),(5711,2,4),(5457,2,5),(5696,2,6),(5666,2,7),(5785,2,8),(5456,2,9),(5326,2,10),(5452,2,11),(5782,2,12),(2803,3,3),(5561,3,4),(5569,3,5),(5521,3,6),(5586,3,7),(5549,3,8),(5534,3,9),(5555,3,10),(5545,3,11),(5582,3,12),(0x15a91e,3,13),(0x5798a,3,16),(0x5d595,3,24),(0x147c18,3,29),(0x2211d4,3,45),(0x2f0eb3,3,47),(0x27a497,3,54),(2344,4,4),(5868,4,5),(5655,4,6),(5335,4,7),(5128,4,8),(5767,4,9),(5833,4,10),(6515,4,11),(5841,4,12),(3008,5,5),(4710,5,6),(5189,5,7),(5534,5,8),(5427,5,9),(5910,5,10),(5518,5,11),(5669,5,12),(3487,6,6),(6088,6,7),(5816,6,8),(5726,6,9),(4542,6,10),(5230,6,11),(5650,6,12),(2957,7,7),(5793,7,8),(5706,7,9),(5414,7,10),(5108,7,11),(5064,7,12),(3183,8,8),(5523,8,9),(5708,8,10),(4910,8,11),(4725,8,12),(2780,9,9),(5334,9,10),(5538,9,11),(5782,9,12),(42910,9,47),(3135,10,10),(5066,10,11),(4898,10,12),(2865,11,11),(6432,11,12),(17248,11,43),(3558,12,12),(0x24cb4,12,43),(0x32a64,16,35),(65253,16,45),(4867,18,43),(0x2f4bd,24,35),(13032,24,43),(36279,24,45),(39890,29,47),(0x3d4bf,34,45),(0x1f4886,34,47),(92491,35,46),(0x304406,35,48),(0x1dce48,35,51),(0xefbd2,35,53),(0xab0e7,35,55),(0x308e50,35,56),(35920,36,43),(0x31a3f,39,48),(0x3809e,39,55),(38989,43,48),(10076,43,51),(11396,43,52),(2298,43,55),(15791,43,56),(0x44af9,44,44),(0xc667c,44,47),(0x6026f,44,58),(0x6a280,45,53),(0xbf69b,46,53),(0x1b1bf8,48,48),(0xd0969,48,50),(0x4ca7b,48,53),(0x12bfa9,48,55),(0xf6499,48,56),(0xf4ed7,48,57),(0x219eb,50,52),(0xc2d15,50,55),(0x103841,52,57),(0x2fefe,53,56),(0xbd99d,53,57),(0x2b513,55,56),(0x477a1,55,57),(0x623cc,58,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(110,![16,4,37,0,-40,1,31,-16,9,35,-14,-30,-21]),(89844,![0,2,3,0,0,1,0,-2,-1,-1,-3,4,2]),(1250,![11,6,-4,0,-24,9,9,18,9,-28,11,27,-40]),(0x2f4e4,![4,3,-3,0,2,-2,2,-1,-1,1,-1,0,0]),(110,![6,-5,-11,0,22,19,-39,-22,-36,-8,9,37,40]),(685,![1,-31,-9,0,-8,20,-40,-2,13,-9,40,-14,-37]),(21102,![1,-1,-1,0,-1,2,1,-2,-2,4,0,-2,1]),(774,![1,-24,-5,0,40,-10,-4,-5,4,-3,-18,-30,6]),(696,![40,-10,-20,0,5,-22,10,21,-25,1,5,11,-17])]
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
theorem conclusion : AffineWireTree.Solves t2291 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2291

namespace W113Vega13.C08.N2292
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2292
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2292.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x135f626c550308,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12f020132020904]⟩,⟨2,0x82612bbd3a0c4,0x1001100111200,[.raw 2 0x1f5f57f 8 0x12f020904013202]⟩,⟨2,0x16d7ff4baaee00,0x2000100111100,[.raw 2 0x3fdf55f 10 0x12f020133012e012c06]⟩,⟨2,0x5257a35dc5f24,0x1001102110000,[.raw 2 0x1f5f5ff 12 0x130012f012e060132020304]⟩,⟨2,0x6e4756fbfb600,0x1001102111000,[.raw 2 0x1f5f57f 10 0x12f012e012c06013202]⟩,⟨2,0x1361c16d93f510,0x1000210101100,[.raw 2 0x1ff775f 26 0x13902012901261421401d0a1c0a1b0a1a0a140a130a0d01d215]⟩,⟨2,0x91f8a697f2980,0x101101210000,[.raw 2 0x375ddff 23 0x1300202932d082b032a281f28160a1528120a1002ac11]⟩,⟨2,0xb2a7254ef4ac4,0x2110010000111,[.raw 2 0x35f7fd5 10 0x13302012f012e012c06]⟩,⟨2,0x26a756ef1a40,0x1001010100102,[.raw 2 0x1f777df 8 0x135020136020104]⟩,⟨2,0x9b8dae0cd8488,0x1001010100112,[.raw 2 0x1f777d7 8 0x135020104013602]⟩,⟨2,0x8a8bbfd783138,0x1210010000111,[.raw 2 0x1df7fd5 6 0x13302012c02]⟩,⟨2,0x13ecd38878cf5c,0x110101011002,[.raw 2 0x35ddd7f 8 0x136020135020104]⟩,⟨2,0x23671f44f5a2c,0x111201010011,[.raw 2 0x357ddf5 26 0x12901261421401d0a1c0a1b0a1a0a140a130a0d01d215013902]⟩,⟨2,0x112c1d7ce52e8,0x111211000011,[.raw 2 0x3575ff5 8 0x134020904012f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2292.length) := [(0x8ac998fa9480a8,1,17),(0x2b7d3ada7e03e8,1,24),(0xaa134e1554120,1,32),(0x47bc1061e62c8,1,38),(0x8adea56f56820,1,43),(0x238c5cb7301bc8,3,15),(0x23357eacd43180,3,16),(0xbb765b200b3800,3,29),(0x11201a8cb1436c,3,40),(0x1bb041b83f08e8,13,35),(0x100224cbeb14bc,13,57),(0xb801a90ab42b30,14,35),(0x942655507390,16,35),(0x7aeef5b2c4fa0,16,43),(0x659f778e6cbb68,16,44),(0x52876338ad5a28,16,45),(0x14bb5752e9abb4,16,47),(0x12762abbc8058c,17,48),(0x435d5486736b64,18,45),(0x1034394a316074,18,48),(0x1057c7dd643b80,19,48),(0x7009dce4a29988,20,35),(0x3005958245f4b4,21,48),(0x10f7c2ad8215e0,22,35),(0xc21c1d938b706,23,48),(0x5b418559338530,24,35),(0x196dda11852984,24,46),(0x8ba6de59bed7e,24,48),(0x23ca0dbdff074,24,55),(0x72e3382afb7738,24,57),(0x39639c51d06a6c,25,45),(0x227e3e340286be,25,48),(0x4ae745af9e904,25,57),(0x276871340dc64c,26,45),(0x59f2a58812d7a,26,48),(0x8cebcefde3220,27,35),(0x4c502bc1524fc,28,48),(0x959f1c76ce8e0,29,32),(0x674ef26bda4a08,29,39),(0x5683cd2b870be0,29,44),(0x1415c928c2c7f0,29,50),(0x568eb7c611e44c,30,57),(0x90be6ee59dce4,31,39),(0x2c78386929eb90,32,44),(0x347c4f9e0295c4,32,57),(0x130c30ea01e55c,33,57),(0x88fdc95bb4e50,34,43),(0x32b7d4d3b94f50,34,50),(0x7f775178ec1678,35,53),(0x5da661b37c910,38,57),(0x59de78454d40a4,39,39),(0x2453c9cfe2cd98,39,46),(0x2c078102e44286,39,55),(0x20e1407cea436,40,45),(0x61946d1d9a82,42,45),(0x24394eae20317,42,48),(0xd1ec7ca0a5ec,43,43),(0x1a5211e43363ac,43,44),(0x135841e7d5ee82,43,46),(0x655043e11217a,43,47),(0x8f1b3cc242c9d,43,48),(0x2ad5f7696b4ee,43,55),(0x8308322c9e5a,43,56),(0xa0f732744dc02,43,57),(0x64acbcdebb67e4,44,44),(0x6a39641fc03c4,44,47),(0x11987541ad8436,45,52),(0x36a382981b54,45,53),(0x4159d8d4b2a96,46,46),(0x404bd11671783e,46,53),(0xe9b759625e3a,46,56),(0x3ce94cc340e0a8,47,56),(0x1e2ecf20d728a,50,51),(0x86a58a7eb80206,50,52),(0x76db5e90600cc,50,53),(0x273398754f93c8,50,55),(0x413ed158db3996,51,51),(0x45546ee626642c,56,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 76
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t2292 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2292

namespace W113Vega13.C08.N2294
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2294
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2294.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x28739,0x1000100121100,[.raw 2 0x1fdf75f 10 0x12f0201390207020106]⟩,⟨2,8612,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12f020132020904]⟩,⟨2,0x1b169,0x2000100111100,[.raw 2 0x3fdf55f 10 0x12f020133012e012c06]⟩,⟨2,27109,0x1001011210011,[.raw 2 0x1f75df5 28 0x12901260a210a1e141a40190a170a150a130a0d01d2150138020304]⟩,⟨2,36547,0x1001011211011,[.raw 2 0x1f75d75 27 0x52e0a2d0a2c0221021f041a061902170212020d0a031917013802]⟩,⟨2,27500,0x1001102111000,[.raw 2 0x1f5f57f 10 0x12f012e012c06013202]⟩,⟨2,34088,0x1021011010011,[.raw 2 0x1f75df5 25 0x322e192d012b01260a210a1d0a190a180a0d4b130138020304]⟩,⟨2,33172,0x110011000211,[.raw 2 0x35f5ff5 8 0x13202012f020904]⟩,⟨2,48767,0x1020110100100,[.raw 2 0x1fd77df 16 0x138012f012e02070801390203020106]⟩,⟨2,8074,0x1020110101100,[.raw 2 0x1fd775f 8 0x131020139020104]⟩,⟨2,2443,0x110211000011,[.raw 2 0x35f5ff5 8 0x13402012f020904]⟩,⟨2,5360,0x2110010001111,[.raw 2 0x35f7f55 12 0x1330203040130012f012e06]⟩,⟨2,0x21409,0x120101010001,[.raw 2 0x37dddfd 12 0x1390134012f06012d020904]⟩,⟨2,0x1a1cb,0x20110101110,[.raw 2 0x3fd7757 8 0x127020139020c04]⟩,⟨2,54387,0x201101111000,[.raw 2 0x3f5d57f 6 0x12c02013302]⟩,⟨2,21965,0x101101211000,[.raw 2 0x375dd7f 11 0x12c02192d012b012a1907]⟩,⟨2,0x28369,0x110012000111,[.raw 2 0x35f7fd5 10 0x13202012f012e012c06]⟩,⟨2,7466,0x110100201100,[.raw 2 0x35dff5f 28 0x138020304012901260a210a1e141a40190a170a150a130a0d01d215]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2294.length) := [(1548,0,0),(1555,0,1),(1980,0,2),(2037,0,3),(2889,0,4),(2699,0,5),(2447,0,6),(1749,0,7),(1479,0,8),(2303,0,9),(2498,0,10),(2880,0,11),(2770,0,12),(1357,1,1),(3337,1,2),(2525,1,3),(1594,1,4),(2652,1,5),(0x26d1e8,1,6),(0x1aab66,1,7),(2673,1,8),(2333,1,9),(1905,1,10),(2127,1,11),(3075,1,12),(0x26d981,1,36),(29427,1,45),(0x454de,1,46),(0x39444,1,47),(0x6572e,1,53),(1329,2,2),(2557,2,3),(1296,2,4),(1705,2,5),(4465,2,6),(2174,2,7),(3090,2,8),(2046,2,9),(2159,2,10),(2563,2,11),(2249,2,12),(1202,3,3),(2054,3,4),(2409,3,5),(2362,3,6),(2370,3,7),(2404,3,8),(2307,3,9),(2392,3,10),(2414,3,11),(2387,3,12),(0x1023df,3,15),(0x3e675,3,23),(0x6c2ba,3,24),(40183,3,38),(0xb6745,3,39),(2063,4,4),(2353,4,5),(1458,4,6),(2352,4,7),(3284,4,8),(1514,4,9),(2540,4,10),(1366,4,11),(1777,4,12),(935,5,5),(2874,5,6),(2187,5,7),(1657,5,8),(2923,5,9),(2784,5,10),(2664,5,11),(2428,5,12),(1360,6,6),(2100,6,7),(2234,6,8),(2300,6,9),(593,6,10),(2519,6,11),(2997,6,12),(624,7,7),(1288,7,8),(2740,7,9),(3510,7,10),(2836,7,11),(3487,7,12),(2117,8,8),(514,8,9),(2132,8,10),(1046,8,11),(2649,8,12),(2080,9,9),(2774,9,10),(2964,9,11),(3153,9,12),(1279,10,10),(2466,10,11),(1505,10,12),(1898,11,11),(1955,11,12),(882,12,12),(91397,12,43),(2548,16,43),(3051,17,56),(0x2d2e9,24,25),(0x1db33,24,35),(9546,24,43),(0xf13cc,24,56),(0x316f7,25,44),(0x1bc94,25,46),(0x1b1cf,26,52),(46812,29,44),(53080,29,48),(0x83d22,31,56),(0x1e2e22,34,35),(0x20ef8,34,44),(0x3c347,34,45),(0xb1eef,35,44),(0xb1dc0,35,48),(0xa3494,35,51),(0x14fcda,35,52),(22474,35,53),(0x4fc99,35,55),(0xb9ec1,39,52),(65,40,43),(554,43,43),(0x1c1c8,43,44),(63196,43,46),(20384,43,47),(56123,43,52),(0x19cd01,44,44),(0xc64c4,44,45),(0x145049,44,46),(0x9477b,44,47),(0xb93a4,44,48),(0x102ecd,44,55),(87008,44,56),(0xa4a32,45,52),(0x1be809,45,53),(0xe658b,45,55),(0x6921f,46,48),(0xf9d8d,47,56),(0x5c604,48,55),(0x1338a1,48,56),(65108,50,51),(0x1949b,50,52),(0x550a7,51,57),(0x11ca14,52,57),(0x30e75,53,57),(51481,55,57),(0x1cb5c,56,56),(99814,56,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(56293,![1,-1,0,0,-2,1,0,2,2,2,0,-4,-4]),(278,![11,13,39,0,-20,-3,33,-5,14,-12,-40,6,0]),(1618,![1,6,-5,0,-17,5,14,9,-23,40,-4,3,16]),(263,![0,7,-10,0,18,14,5,-10,-1,-5,-18,-40,23]),(57297,![2,0,2,0,-1,1,-1,4,2,0,-4,0,-3]),(101,![17,4,24,0,-15,12,-6,37,18,3,-40,-1,-29]),(319,![9,21,33,0,-1,-40,14,-27,10,14,-14,32,6]),(56,![17,-9,-3,0,-17,12,1,7,-40,17,5,33,-3]),(1774,![40,-17,-2,0,39,-12,-20,-9,-16,-6,-19,-12,2]),(34,![21,15,-40,0,6,-24,34,16,7,11,9,-4,-26])]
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
theorem conclusion : AffineWireTree.Solves t2294 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2294

namespace W113Vega13.C08.N2295
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2295
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2295.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0xd36fd2116bc3283d832,0x2000100111100,[.raw 2 0x3fdf55f 10 0x12f020133012e012c06]⟩,⟨2,0x747e2b34a217e56d9c4,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12f020132020904]⟩,⟨2,0x16d42a92a41cd651ad8,0x1001100111200,[.raw 2 0x1f5f57f 8 0x12f020904013202]⟩,⟨2,0xf8d1a4f3c6f2bdc974,0x1001102111000,[.raw 2 0x1f5f57f 10 0x12f012e012c06013202]⟩,⟨2,0x2216251339077213894,0x100102110100,[.raw 2 0x37df5df 12 0x1320130012f06012e020304]⟩,⟨2,0x53924b801b242079c64,0x100102111100,[.raw 2 0x37df55f 10 0x132012f012c06012e02]⟩,⟨2,0x377d909736fdf71dc1e,0x1000210101110,[.raw 2 0x1ff7757 25 0x13902193832361935192e192c012b01261e1d0a180a0e6415]⟩,⟨2,0xbfd6f7297c5a150d40,0x110211000011,[.raw 2 0x35f5ff5 8 0x13402012f020904]⟩,⟨2,0x7ddcec1891d590461fc,0x110101011002,[.raw 2 0x35ddd7f 8 0x136020135020104]⟩,⟨2,0x2cef38777a1560eee88,0x2110010000111,[.raw 2 0x35f7fd5 10 0x13302012f012e012c06]⟩,⟨2,0xed3d990f6a258c64ce,0x1010010200111,[.raw 2 0x1df7fd5 11 0x192d012b012a1907012c02]⟩,⟨2,0x51f4ec4a097f719fa70,0x1210010001111,[.raw 2 0x1df7f55 8 0x133020304013002]⟩,⟨2,0x22b15e9df20abb48c28,0x1021011010011,[.raw 2 0x1f75df5 25 0x322e192d012b01260a210a1d0a190a180a0d4b130138020304]⟩,⟨2,0x2c65bd1f7bb7a92b5d4,0x110012000111,[.raw 2 0x35f7fd5 10 0x13202012f012e012c06]⟩,⟨2,0x131c0dcdf29f539b916,0x1001011211011,[.raw 2 0x1f75d75 27 0x52e0a2d0a2c0221021f041a061902170212020d0a031917013802]⟩,⟨2,0x3aa635878c29e979062,0x110100200100,[.raw 2 0x35dffdf 27 0x13802052e0a2d0a2c0221021f041a061902170212020d0a031917]⟩,⟨2,0x2053fa1ca2a9e362f6,0x111201010001,[.raw 2 0x357ddfd 25 0x193832361935192e192c012b01261e1d0a180a0e6415013902]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2295.length) := [(0x28d59c85b1b291dbf57c,1,18),(0x3ceac7faf950eec58a,1,40),(0x36068413a5b91805e31c,3,15),(0x4b5008ca69f00d8967c,3,20),(0xeff1bcaf854c8e1c850,3,29),(0xc05b770b3b998b5e0de,3,38),(0x351a47c5251a2fefe50,3,40),(0x9f0a74ee7a4d2ff6fa,3,43),(0x14113e1e88345769f42,13,57),(0x474ceb0994e07c70da8,14,35),(0x3370e0c0723f5540dc0,14,50),(0x558743342361cf1b514,16,45),(0x5669e2567fcf2cf4b86,18,45),(0x66253ca5f289e53fbe,18,48),(0x8f0598865a8baa0fe08,19,35),(0x10ef989de2bd528354e,19,45),(0x68fa1f7073ebc2b1142,19,48),(0x1ccc45d19b33fcc52300,20,44),(0xe3fc75d652104045cac,22,56),(0x573127bf2a1cda61608,23,48),(0x79d58ff5f2a1dd8b14,24,24),(0x16dab46af699844cd89c,24,34),(0x1adb79a9bb48b676696,24,43),(0x1987db8581c989c7e8d2,24,44),(0x2078e8f399518018b7b8,24,46),(0x4109788cde50b31f9a,24,52),(0x1dc9c34adb24fe6f9a66,24,56),(0x3898532829c000a2cf5c,24,57),(0x71c2b12da2d8fa462c4,25,25),(0x1e4d2e4783aaa62a3a4,25,57),(0x35db873ba917860b2a,26,53),(0x39fb41e40c68c18ce6,26,56),(0x6d63c4bf3d271753a5e,26,57),(0x1902928b35c4d896c6f0,27,56),(0x1a04af215b4d1933616,29,43),(0xa7e0f38a5061075ff86,29,45),(0xa3577daae7c2e761a52,29,50),(0x22825d4c89e242b1984,31,31),(0xa721f4bf88abcda9e64,31,44),(0x1f072f2bc67b04af5c8c,32,44),(0x1ae4f194934bc681216e,32,46),(0x8fe45c791381f99186,32,52),(0x34516e4e819e2b21a434,32,56),(0x23c465ca4b63f059549a,32,57),(0x23b8b3035056a52fd42c,33,44),(0x7b85d89bffe07d2fea8,33,52),(0x235e5b84b3d30d2d94f2,33,57),(0xcd214959ba4a32ef3b2,35,51),(0x2ed1362e9fe30fae664e,35,53),(0xbfbfdb694a6ce593691,39,39),(0x3858c54626df38004099,39,46),(0x32b10cad6c188575e273,39,52),(0xcaf75df641a12a7bd5d,39,56),(0x1fe8c1049f12cb22cc,40,43),(0xa46e8db96f732390f0,42,48),(0xd158718275f1c0986,43,43),(0x56f5f36ebae5495a2ce,43,44),(0x435edf0d6a1f871260c,43,45),(0x231773dd2aa13dbcfbd,43,46),(0x1a502d51a3b4021afed,43,47),(0x50a789329ae0061ae98,43,54),(0x2852dd958086ebeddc9,43,56),(0x47c013ec8606d67541b,43,57),(0x222a178f7f057eec8f1a,44,56),(0x2b351151d007671f36d0,45,51),(0x449bdf7766bf7a2c9ae3,45,57),(0xdfef6bd87958bb043f7,46,46),(0x7662b4ee71ae4e8341,46,50),(0x1c34b57abd5243d24884,47,48),(0xcbaec096aaeac07120,47,57),(0x8b3d5ab0fe3187eed19,50,51),(0xebef3246533f5e65,50,52),(0x2fc9a14c40ff507457ad,50,53),(0x13f52b6512714ca67a3e,50,55),(0x256ba4c4c73b9dff0ec0,51,51)]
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
theorem conclusion : AffineWireTree.Solves t2295 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2295

namespace W113Vega13.C08.N2298
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2298
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2298.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0xaf2eee4b8c742bc8f84,0x1001102110000,[.raw 2 0x1f5f5ff 12 0x130012f012e060132020304]⟩,⟨2,0x183d746f7bde6371998,0x2110010000111,[.raw 2 0x35f7fd5 10 0x13302012f012e012c06]⟩,⟨2,0x6e5c7b6d0c08a35457c,0x1210010000111,[.raw 2 0x1df7fd5 6 0x13302012c02]⟩,⟨2,0x4f5f09a3431f3ac9eda,0x1001020111000,[.raw 2 0x1f7f57f 21 0x136023c32012a012946240a210a1f0e1b0a187811]⟩,⟨2,0xa611c077c41188b31c,0x1010010201111,[.raw 2 0x1df7f55 23 0x2932d082b032a281f28160a1528120a1002ac11013002]⟩,⟨2,0x26185ce1ed568455416,0x2000100111100,[.raw 2 0x3fdf55f 8 0x12f02012e020b04]⟩,⟨2,0x31a5e95b7905e15c9a,0x1000100121100,[.raw 2 0x1fdf75f 26 0x12f027d367d32012b0126141e3c1d0a1c0a1b141a1e0d01c815]⟩,⟨2,0xa4203d1fce0272b7250,0x1001010121000,[.raw 2 0x1f7777f 23 0x1360219331e321e2f012a14210a20161d0a190a185013]⟩,⟨2,0x23a80b04d40fb3a9728,0x1100100121100,[.raw 2 0x17df75f 33 0x12f020b043236193432321430142f322e012b192702200a1f161d02190218371b]⟩,⟨2,0x22e100250af897b34d4,0x2100100111100,[.raw 2 0x37df55f 8 0x12f020b04012e02]⟩,⟨2,0x10e8bbcb7a47d188900,0x101101210000,[.raw 2 0x375ddff 23 0x1300202932d082b032a281f28160a1528120a1002ac11]⟩,⟨2,0x50ef0f7db79dfa2149a,0x1010010201110,[.raw 2 0x1df7f57 11 0x12d02192c012b012a1907]⟩,⟨2,0x6468e68f8ae50a5128,0x110012000111,[.raw 2 0x35f7fd5 10 0x13202012f012e012c06]⟩,⟨2,0x12748ff5bfbeab1387c,0x110012001111,[.raw 2 0x35f7f55 12 0x1320203040130012f012e06]⟩,⟨2,0x6d9f8d5cf96fd28ca90,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2298.length) := [(0xedd66d37e1b83a41364,1,13),(0xf047af12ef65f0144c,1,38),(0x1202d512ce8b779420,1,41),(0x11efad4ea5b6917fb7c4,3,32),(0x29ab5f2a0ff2d335c8,3,41),(0x7870d7b67121aa95ba,3,43),(0x3309610c35b0d96fb8,13,45),(0xcb9a2576a4f4212aa78,13,52),(0x2a2996baab1ca144526,13,53),(0x14309b449b6d54f614d2,14,46),(0x16c32d46e497913766c,14,52),(0x1687ae6611cc7e480c92,14,53),(0x203a7da07e4bddf5008,16,16),(0x1b6fac689beec9b148e,16,43),(0x58793b11766aebba4a6,17,52),(0x28163a11cf4433352fc,18,25),(0x1ec1d9b0061e151ccfc,18,35),(0x44ead9e036875a763a,18,43),(0x1050b4b2177dd41eefb6,18,48),(0xcf91e16f1831260dcf6,18,50),(0x25e710eb0938f36b574,19,19),(0x2d0491ce5e01fccb6d1a,19,47),(0x2a8d486d8e5df16fca2,19,51),(0x4fc2ca33b958a890734,20,35),(0xffbaaf080d4ecb656,20,43),(0x4af959af5e75ad47966c,20,45),(0x1100e024a284a349314a,20,48),(0x5b3113e9be2d4f2ffd4,20,50),(0xe6bc9eda53faebe5a4,21,29),(0x4ba8a5b3e089fb3b57a,21,52),(0x236e44ace487c15c0e8,21,54),(0x110750fe64eb4c46e64,22,43),(0xe4ae4a118709172aecc,22,46),(0xfc38c2a68795d057ae4,22,48),(0x14f72e19f62286b45db4,24,35),(0x9114134325e0815d70e,24,39),(0x2829785f4db9b8f6494,24,45),(0x5263b67e39eec582180,25,29),(0x9c1acf63a9a0e30d440,25,46),(0x2cf548a54bf7f87eb7a,25,47),(0x11d3e7a20a666610d448,25,54),(0x9a5ac5dd8aefb72844,26,46),(0x95fcce256c6058f034,28,43),(0xb3e6b2752886eab4116,28,48),(0x949932361acf1cdc25c,29,29),(0x2a1b412a3288570ed90,29,30),(0x4ee0e2b0a139b0cc314,29,32),(0x4cef39391c41524523c,29,33),(0x2c7bf424c3a35358787c,29,35),(0x75698da1f31b0581f5c,29,45),(0x10cdb6a5e494f85101a6,29,50),(0x4b82519a2bcbdd53be0,30,31),(0x2c68732828daddade38,31,31),(0xfd283549ef077465c6,31,40),(0x7c8c31325761f137ac,32,44),(0xbcee94666934fece142,32,52),(0x13ab4395ac3e8586026,32,53),(0x129a9fab657fb5940ba,34,42),(0x116d1cec4a5c82cb9c,35,40),(0x8566e4f9406d144c45,38,39),(0x158a54d64f67891591d,38,52),(0x994fe8036687db2550,39,39),(0xe3219310f94addb93,40,43),(0x17b67cf1ee6a10390cb,40,54),(0xac698f9c4950c5bed6,41,46),(0xbda1293da09e8e2a06,41,47),(0x1fc9588880c9593cafb,41,54),(0x1faa9086546dfe49b00,42,46),(0x443de93f775432f799c,42,48),(0x8355fe2b80433f7d2c,43,44),(0xa2bd4e4206aa25b33,43,45),(0x3a11b021b7e99889bb4,43,46),(0x14c80c50930208caa63,43,52),(0x11c80683b721429fb7c,43,53),(0x6ad052123f940ad935,43,54),(0x5d201fc5d3f59d05d4c,51,51),(0x362bf9d6841d436b028,51,53)]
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
theorem conclusion : AffineWireTree.Solves t2298 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2298

namespace W113Vega13.C08.N2300
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2300
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2300.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x4daf7757b217f4e46330c,0x1001201110001,[.raw 2 0x1f7d5fd 31 0x7d3603903003a92f03902e0b2b062a0a1d3c1732160a153c1204bf17013702]⟩,⟨2,0x27c7af032ebe80fc04234,0x110012000111,[.raw 2 0x35f7fd5 10 0x13202012f012e012c06]⟩,⟨2,0x69d844d81e96208b534c,0x2110010000111,[.raw 2 0x35f7fd5 10 0x13302012f012e012c06]⟩,⟨2,0x10059ff5f2826d75a2be0,0x1001102111000,[.raw 2 0x1f5f57f 10 0x12f012e012c06013202]⟩,⟨2,0x414dac6efd7ce4d9af590,0x1210010000111,[.raw 2 0x1df7fd5 6 0x13302012c02]⟩,⟨2,0x636f4f1b53cd660dc1d8c,0x1001001110201,[.raw 2 0x1f7d5fd 13 0x1934012b012a32061909013702]⟩,⟨2,0xd75d179792d3aad3d7be,0x1010010201111,[.raw 2 0x1df7f55 23 0x2932d082b032a281f28160a1528120a1002ac11013002]⟩,⟨2,0x351b33ba84919d0b537bc,0x110210001111,[.raw 2 0x35f7f55 27 0x29337082b032a281f0a1b281628120a1002ac110130012f012e06]⟩,⟨2,0x437dd8383283ffe33ecd6,0x1012010000111,[.raw 2 0x1df7fd5 15 0x19371934192e012b012a190b012c02]⟩,⟨2,0x5db7725515ddf9b350bae,0x110210001110,[.raw 2 0x35f7f57 31 0x137027d3603903003a92f03902e0b2b062a0a1d3c1732160a153c1204bf17]⟩,⟨2,0x38ff1514d4ea33f4a43f0,0x1000100111200,[.raw 2 0x1fdf57f 27 0x12f0219371e343c321930192e1e2c012b0e1b0c160a0e020d5a17]⟩,⟨2,0x1b5f6e94425f379943b94,0x2000100111100,[.raw 2 0x3fdf55f 10 0x12f020133012e012c06]⟩,⟨2,0x99716da369952b821392,0x1000200111100,[.raw 2 0x1fff55f 15 0x12f021937192e192c012b012a190b]⟩,⟨2,0x2bde2be35b3cf384ca16a,0x1001010111200,[.raw 2 0x1f7757f 8 0x134020704013602]⟩,⟨2,0x13b40af00fe6caf49a52e,0x1100100121100,[.raw 2 0x17df75f 34 0x133012f012c064b374b341932323001962e192c062b19270126141e0a1d0a196419]⟩,⟨2,0x511d448a2daafbd5f808e,0x100102111100,[.raw 2 0x37df55f 10 0x132012f012c06012e02]⟩,⟨2,0x1e1c45b04a6cbf1f8c97c,0x120100111100,[.raw 2 0x37df55f 23 0x32373234022b012a012832221e200a1d0a106413012e02]⟩,⟨2,0x40657b487b7d757a55da0,0x121101010001,[.raw 2 0x375ddfd 19 0x1937193619341930192e012b0128190f012d02]⟩,⟨2,0x3f944afab39c409628d9e,0x1020010101110,[.raw 2 0x1ff7757 19 0x12d021937193619341930192e012b0128190f]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2300.length) := [(0x26b007a8753a747d88388,1,13),(0x33144192912866e62eaaa,3,38),(0x33958671417bb5571f7fe,3,40),(0x47508b512f8e6998d2648,13,19),(0xb9dd5fdd4fcc87529464,13,25),(0xbbd108ce822bf48de314,13,43),(0x6d5268cc8d1be386a2a6e,13,46),(0x5d2cfec7cfb1bd9aaa440,13,53),(0x294ab049690b32d0c5078,14,14),(0x30372b8d0bced4337da26,14,51),(0xbf4e8c3e19415064ff52c,16,16),(0x11c3a53ac2116f1ac985a,16,43),(0xf818af8f924552a9fe00,17,18),(0x52d74c97ea0150afc8484,18,18),(0x2d2412a95926c4b9b9a6,18,43),(0xae8dae5a5e2e6fa07f8c8,18,52),(0x11ee675fb42e9607333e6,19,51),(0x1902d5f291a8be36bcff30,19,52),(0x15e9bc39ec843d99051ea4,20,35),(0xe05bd3f619f5b203ca8c,20,43),(0x8792047b5691ad6145bce,20,45),(0x9a44c7366e20f58e155dc,20,48),(0x2995a5df8ac2b8983ed9a,21,46),(0x34f3a81b4a700547b48be,22,46),(0xa47377cb76cff35afb988,23,48),(0x194000308a13a47b62664,24,25),(0xc466e133aef8f3c20cdc,24,39),(0x54ba4ca378c3c608b0f4,24,47),(0x271cba6077b484a2af38c,25,29),(0x1d9f3e5243014202255a,25,41),(0x5a8faa78ca7a1401eeb0,25,43),(0xa661c9162abe6db961b0,25,46),(0x865d37ee39eb845f9d0e,26,43),(0xf21269ec95553a278b734,26,45),(0x8af30d7245e923fbb6cdc,26,52),(0x18379968eba1548b17dcac,27,46),(0x799f7791a5463a1174aa,28,43),(0x12975e98dbb6616d426fd8,28,48),(0xddcba2feda0e0274cd28,29,29),(0x3ff3bc10549b5804c96c,29,43),(0xcbf6961d235413f8a7036,29,48),(0x1f7ec349ebdc5d57fb4a78,30,55),(0x6f5e349d3460630828a8,31,40),(0x3f20007959311b3475ffa,31,50),(0x1068ea81102a0b3d641092,32,44),(0xb07617838384b8ed296e,33,43),(0x1792a81272f418b77d4a6,33,48),(0x1143cd8529168267c5a3c,33,50),(0x5a68dfed82841dddbe02c,33,51),(0x390fba1c3be0bb6f716e,34,42),(0x81ddbf368167b893cbd6,35,38),(0x23222cb83fdf045691f2a,38,39),(0x31fbea2ce372c1c0dd186,38,52),(0x3772e8bfb683809d334a,38,54),(0x9aa3fe8e93e00a09e579c,39,39),(0x86412d59b9e3ed907980,39,40),(0x34fe2b3568835f2f47b2c,39,49),(0x360a07edcf3d84e478f5,40,43),(0x4559bc99374fa27034970,40,46),(0x10d76da9a7d8b11b3a01,40,47),(0x1f1ba119bab522d1d5bcf,40,52),(0x62a958400351170b76f,41,46),(0x6abd79f516f8e1c468ae,41,47),(0x148e4cad9187fda9574dd,41,55),(0x123ea739ed6874da9b885,42,45),(0x77c967ed7d0134d1afb7,42,47),(0x10806454e0af94c31273c,42,48),(0x109840229ff1f06543c4,42,49),(0x1433fd159f16663719750,42,52),(0xdf7855820d70c6814f5b,43,44),(0x19e3958d09ecd6a0dd242,43,45)]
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
theorem conclusion : AffineWireTree.Solves t2300 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2300

namespace W113Vega13.C08.N2302
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2302
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2302.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 22 → CachedRows.Data := ![⟨2,0xc82bbe807592f2008f42,0x1001102111000,[.raw 2 0x1f5f57f 10 0x1380131013006013202]⟩,⟨2,0x3b3da38b52a581bd52812,0x1001010111200,[.raw 2 0x1f7757f 8 0x134020704013602]⟩,⟨2,0x1ac62b44fe49773a776ce,0x1001102110000,[.raw 2 0x1f5f5ff 12 0x130012f012e060132020304]⟩,⟨2,0x46e941373d8867a29043e,0x1001001210001,[.raw 2 0x1f7ddfd 8 0x137020127020b04]⟩,⟨2,0xb80309ad708dc6384feba,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12f020132020904]⟩,⟨2,0x2999b40591522862d800,0x201101111000,[.raw 2 0x3f5d57f 6 0x12c02013302]⟩,⟨2,0x188a79382d22dbefc58fe,0x2000100111100,[.raw 2 0x3fdf55f 8 0x12f02012e020b04]⟩,⟨2,0x2843c193fc2c0a330ef8e,0x2100100111100,[.raw 2 0x37df55f 8 0x12f020b04012e02]⟩,⟨2,0xff0f5470d279529b0adda,0x1101001010021,[.raw 2 0x177ddfd 10 0x1380133013006012702]⟩,⟨2,0x522632e0703d0b6f6148c,0x1110010000211,[.raw 2 0x15f7ff5 29 0x133020538053750345030192f322e012b1e270220201f021b02183c19]⟩,⟨2,0x88ea857e8bb25926b2e46,0x1210010000111,[.raw 2 0x1df7fd5 6 0x13302012c02]⟩,⟨2,0x160b2596520c137d67180,0x2110010000111,[.raw 2 0x35f7fd5 10 0x1330201380131013006]⟩,⟨2,0x30b5f6391d352af82c58e,0x2101001010011,[.raw 2 0x377ddf5 10 0x1380133013006013102]⟩,⟨2,0xdc29edce808a64f9876a,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0xd0d97654379e03a312ec,0x110110201110,[.raw 2 0x35d7f57 8 0x127020b04013702]⟩,⟨2,0x342067a8af3691dd384dc,0x2001001011011,[.raw 2 0x3f7dd75 10 0x1380201330131013006]⟩,⟨2,0x1b8d9f96bd7bd2a0b60cc,0x1010010201110,[.raw 2 0x1df7f57 11 0x12d02192c012b012a1907]⟩,⟨2,0xfebc0d92edae03b00cc0,0x110012001111,[.raw 2 0x35f7f55 12 0x1320203040130012f012e06]⟩,⟨2,0xc1bb4a2d3ac5cfb22842,0x1010010200111,[.raw 2 0x1df7fd5 11 0x192d012b012a1907012c02]⟩,⟨2,0x27a3bd6942ccd6ffb74a8,0x110110200110,[.raw 2 0x35d7fd7 12 0x13301300127060137020304]⟩,⟨2,0x114bc2a7a4968ed244670,0x110101000211,[.raw 2 0x35ddff5 8 0x136020134020704]⟩,⟨2,0x16833e939da75a5a03772,0x110111020011,[.raw 2 0x35d5ff5 27 0x6430062b0129642701fa24321f141e0a1d0a18640d029315013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2302.length) := [(0x3d05e5308c0da6acb280,3,38),(0x1299888c1c8e4def85982,13,43),(0x10115698baf9e99f1b6fe,14,43),(0x753a08ae156e1b3127066,14,46),(0x775b1099cb8c121ba17dc,16,16),(0x1748eb12e2dadf00c6a98,16,43),(0x118e857ce027bb002fdc70,16,51),(0xe256a1a07fc4aca6d3bc2,16,53),(0x262e57eda62cd8aebfc5e,18,43),(0xc7c610b75517d3bc7bf7c,18,48),(0x7382f91485288a5ec6ecc,18,53),(0x6be206acc089c120e980e,19,48),(0x55efb18cfd7f029f40d4c,20,20),(0x49fa0a18c85291a70f450,20,45),(0x208a68e3513322c3e14f4,20,47),(0x503172e037af4dee90068,23,48),(0x513c7eb352a7c8f6ae8c,23,52),(0x24158a84fa6ee0bbfa98,24,38),(0x3112450368bb11182c82,24,40),(0x44aad0f98bf5bc31220,24,43),(0x7bd2121002af4ea8a5c8,24,45),(0x9fe4528c30ef575f493c4,24,46),(0x1271b67c70ceb1c791c0b6,24,47),(0xff54c0360e27e436d0e58,24,52),(0xd8a817001c6dc9971e7c,25,29),(0x180297ea530abffdd2c0,25,43),(0x8cfd67f30c7a7ce78b166,25,46),(0xacfc4efb3d50364cdb926,25,52),(0xf3916d59ba9c013c5336e,25,56),(0x17d40bd99e375b86bcb2da,26,46),(0x4ff0245081e71dfbd92b0,26,52),(0x880e0dbc875f02a8baf80,26,56),(0x7261e2ee4d66cb8933f78,27,30),(0xf01b67c6de06e7e9705a8,27,46),(0x3ce8accbbb81c3d14ff7c,28,31),(0x1a5747fb3e36f8e63f030,29,30),(0x7990df78a1504eea04aa0,29,32),(0x268b10d0ef4036502c8a,29,40),(0x202562e7bdc19c0b724,29,41),(0x1bf6bdeca263228208a0e,29,44),(0x5a51e47f56286a9647d3a,29,48),(0xdb122fb3bac62cc917fa0,31,35),(0x4f550ad567b2e906a94,31,40),(0x66a2c9ad593767d69549e,31,50),(0x2445a9b0c62774f2f3aef8,32,44),(0x10e0feb158ed79dc96ee5a,32,53),(0x605075e1653e89786178,35,42),(0x1af7c13f8362a5fa565d8,37,43),(0x49b9f4a66d82c5c0d9c5,38,39),(0x15073534cd6a8b464e1d,38,43),(0xc03d657d105381566632,38,44),(0x1d6c67cbe64d0160a34d8,38,46),(0x235afd0cf76e39392958f,38,52),(0x4ffaa0b6ddd09133cddc4,39,40),(0x3ede90c7aab08f4569f87,39,42),(0x25cd7e99ca626f41c5b2,40,43),(0x30cc06b9efeb96511a1be,40,46),(0x7d66e7ac3e606e589fa0,40,48),(0x1071fd8a66fedbc9aac7,40,50),(0x3ac43cd016704e9572da,40,53),(0x7487dccaa1c854c9f268,40,56),(0x260288a80d5ba430adb4,41,43),(0x21d555f163b17d586c097,41,52),(0xe3a47c257d16d97b3cb0,41,53),(0x359736d1be31df7e60a18,42,46),(0x2adc18a0ba8d8ce22b3c3,42,48),(0x198fdd9b23000f9811ec6,42,53),(0x3ba26b419a61ee1fe947d,43,47),(0x24e7124a983cad6686096,43,51),(0xa507d87bf8c22488f60ae,47,53)]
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
theorem conclusion : AffineWireTree.Solves t2302 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2302

namespace W113Vega13.C08.N2303
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2303
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2303.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,15572,0x1001010111200,[.raw 2 0x1f7757f 8 0x134020704013602]⟩,⟨2,0x3f2fe,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12f020132020904]⟩,⟨2,29454,0x2000100111100,[.raw 2 0x3fdf55f 8 0x12f02012e020b04]⟩,⟨2,29208,0x1001102110000,[.raw 2 0x1f5f5ff 12 0x130012f012e060132020304]⟩,⟨2,35263,0x1001102111000,[.raw 2 0x1f5f57f 10 0x12f012e012c06013202]⟩,⟨2,0x24367,0x1210010000111,[.raw 2 0x1df7fd5 6 0x13302012c02]⟩,⟨2,47981,0x10110201110,[.raw 2 0x3dd7f57 8 0x127020137020b04]⟩,⟨2,93155,0x110110200110,[.raw 2 0x35d7fd7 12 0x13301300127060137020304]⟩,⟨2,3136,0x110110201110,[.raw 2 0x35d7f57 32 0x7d3801af35642d642c062b012801af270a20321f0a1e3c1d3c1003c219013702]⟩,⟨2,0x26091,0x1101001210001,[.raw 2 0x177ddfd 8 0x137020b04012702]⟩,⟨2,3297,0x2110010001111,[.raw 2 0x35f7f55 12 0x1330203040130012f012e06]⟩,⟨2,49949,0x2111011000011,[.raw 2 0x3575ff5 8 0x12e020b04012f02]⟩,⟨2,22764,0x110012000111,[.raw 2 0x35f7fd5 10 0x13202012f012e012c06]⟩,⟨2,84770,0x1001001210011,[.raw 2 0x1f7ddf5 10 0x1370201040138020304]⟩,⟨2,22517,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2303.length) := [(2124,0,0),(4731,0,1),(5336,0,2),(4777,0,3),(3749,0,4),(4502,0,5),(4501,0,6),(4771,0,7),(4216,0,8),(4482,0,9),(4780,0,10),(5033,0,11),(4876,0,12),(2648,1,1),(4277,1,2),(4499,1,3),(4328,1,4),(4939,1,5),(5340,1,6),(3990,1,7),(5095,1,8),(5285,1,9),(3171,1,10),(4898,1,11),(4597,1,12),(0x20a63,1,52),(2751,2,2),(4510,2,3),(4829,2,4),(3834,2,5),(3518,2,6),(4661,2,7),(3302,2,8),(3559,2,9),(5424,2,10),(4889,2,11),(4588,2,12),(2257,3,3),(4792,3,4),(4510,3,5),(4507,3,6),(4505,3,7),(4507,3,8),(4490,3,9),(4547,3,10),(4536,3,11),(4513,3,12),(0x52d5a,3,15),(0x2311f,3,26),(0x4fd69,3,30),(0x18b16,3,31),(88424,3,53),(1805,4,4),(4840,4,5),(5385,4,6),(4924,4,7),(5289,4,8),(5351,4,9),(4423,4,10),(4190,4,11),(4367,4,12),(2483,5,5),(4996,5,6),(4301,5,7),(5123,5,8),(4998,5,9),(3880,5,10),(4511,5,11),(4640,5,12),(1943,6,6),(4345,6,7),(4400,6,8),(4132,6,9),(4807,6,10),(5106,6,11),(5290,6,12),(2360,7,7),(4462,7,8),(4365,7,9),(5035,7,10),(4132,7,11),(4201,7,12),(0x164028,7,36),(2487,8,8),(4519,8,9),(4670,8,10),(4569,8,11),(4995,8,12),(2141,9,9),(4562,9,10),(4945,9,11),(5196,9,12),(2572,10,10),(3547,10,11),(3524,10,12),(2507,11,11),(4535,11,12),(2147,12,12),(0x36b17,12,43),(0x3fc0a,13,34),(523,13,36),(38684,14,46),(9394,17,43),(6554,18,43),(0x1c205,18,44),(0x7aac5,18,46),(0x27b53,18,48),(0x3de6f,20,52),(4582,23,43),(0x5b039,24,34),(0x2086e,24,39),(0x9546c,24,45),(0x36cf8,24,52),(19736,24,54),(0x9e54f,25,46),(73604,27,46),(0x438f4,29,31),(0x4b7fd,29,35),(0x4468c,29,39),(92784,29,46),(0x2f992,29,55),(0x1ce28,29,56),(0xd9d06,31,46),(0x81ee8,31,52),(91441,32,53),(0xb76bf,36,39),(0x1b9a1,36,45),(0x5cffa,36,50),(0x18a83e,36,52),(0x38d51,36,56),(21669,39,47),(2901,43,43),(0x1f355,43,44),(88541,43,46),(0x1e30d,43,47),(6058,43,48),(1317,43,52),(22438,43,53),(430,43,55),(0x11c1d2,44,44),(0xc8ce3,44,47),(0x144eeb,44,52),(0x1210cd,44,54),(55497,45,51),(0x53923,45,53),(0x4f78c,46,46),(0x6d675,46,48),(0x3a006c,46,52),(0x5e48e,46,53),(0x28bcb,46,54),(98243,46,55),(0x158100,47,52),(0x2b867,47,53),(92642,48,48),(0x1631c9,48,52),(0x9951a,48,54),(0x346be,51,51),(0xd07ea,52,53),(0x5a3e9,53,54),(0x8967c,53,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(259,![7,28,10,0,1,-8,20,-13,-11,-11,-40,26,26]),(914,![24,-6,20,0,-13,-19,29,-22,-17,0,-37,40,24]),(516,![6,25,-4,0,17,-1,-40,-2,-33,-33,23,27,27]),(569,![8,40,-4,0,-2,8,-3,-17,-12,-3,-27,33,24]),(20454,![4,-4,-1,0,0,0,2,1,-2,1,-3,2,-1]),(1022,![36,-40,-6,0,-1,-1,20,6,-20,14,-30,22,-12]),(412,![19,-6,35,0,-1,-22,-31,5,-40,-30,25,13,3])]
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
theorem conclusion : AffineWireTree.Solves t2303 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2303

namespace W113Vega13.C08.N2306
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2306
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2306.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 24 → CachedRows.Data := ![⟨2,0x791a746c021b87d2e27c,0x1001100111200,[.raw 2 0x1f5f57f 19 0x534052f011d011b0118011401120a0f013202]⟩,⟨2,0x8191e9038dddb381cf08,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12f020132020904]⟩,⟨2,0xc904c67bc8b17a5512de,0x2000100111100,[.raw 2 0x3fdf55f 10 0x12f020133012e012c06]⟩,⟨2,0x3665dc5396bcfb776bc0,0x1001000111002,[.raw 2 0x1f7f57f 17 0x137021e32192f01290a240a1f0c1b3c0d]⟩,⟨2,0x5858fe9f9e6285bb1c98,0x1001102110000,[.raw 2 0x1f5f5ff 12 0x130012f012e060132020304]⟩,⟨2,0x592570994487aa13afc,0x1001100111002,[.raw 2 0x1f5f57f 19 0xa370a24011d011b0118011401120a0f013202]⟩,⟨2,0x2e84bb61fadf5c544d3e,0x1001000211001,[.raw 2 0x1f7fd7d 34 0x13702323502de3201e1307d2f642d072a4b2703265a1e461d321928184610048d1b]⟩,⟨2,0x48032773edc8c9c773c2,0x1101000110002,[.raw 2 0x177f5ff 19 0x137013301300605350534061f021902140a0b]⟩,⟨2,0x49146f414f699dc8c76a,0x100102111100,[.raw 2 0x37df55f 10 0x132012f012c06012e02]⟩,⟨2,0xb0125c74cff7b8ad37ca,0x1001001210001,[.raw 2 0x1f7ddfd 18 0x13701320130012f012e0a01360130012d06]⟩,⟨2,0x1e11b0b0e2279bfcd506,0x2110010000111,[.raw 2 0x35f7fd5 10 0x13302012f012e012c06]⟩,⟨2,0x18937cf6138db23dd5c,0x1012011000011,[.raw 2 0x1df5ff5 10 0x12e0201360134013006]⟩,⟨2,0x2dffe1e17cb945d8455c,0x2111011000011,[.raw 2 0x3575ff5 10 0x133012e012c06012f02]⟩,⟨2,0x2e62733d6b5ca3c666a8,0x10110201110,[.raw 2 0x3dd7f57 12 0x12702013701320130020c08]⟩,⟨2,0x540d81974cda7eae2296,0x1210010000111,[.raw 2 0x1df7fd5 6 0x13302012c02]⟩,⟨2,0x425e34a2709a88c40256,0x1001010121110,[.raw 2 0x1f77757 14 0x134020702010601350133012c06]⟩,⟨2,0xc3e1cecacd7039aeacc,0x110012001111,[.raw 2 0x35f7f55 12 0x1320203040130012f012e06]⟩,⟨2,0x9c32fb47d46c1d9c4238,0x1121001010001,[.raw 2 0x177ddfd 14 0x13501340233012e022c0a012702]⟩,⟨2,0x112f3261c10da1656f96,0x10111001112,[.raw 2 0x3dd5f57 19 0x5350534061f021902140a0b01370133013006]⟩,⟨2,0x1a867528929f7cd45c00,0x110111200110,[.raw 2 0x35d5fd7 34 0x323502de3201e1307d2f642d072a4b2703265a1e461d321928184610048d1b013702]⟩,⟨2,0x269d84676acfa0fafd9a,0x111211000011,[.raw 2 0x3575ff5 10 0x1360130012e06012f02]⟩,⟨2,0x415a266ec0a2e7a02b04,0x110101020011,[.raw 2 0x35ddff5 14 0x1350133012c0201080134020704]⟩,⟨2,0x9873701608b00243c86,0x112111000011,[.raw 2 0x35d5ff5 10 0x1360130012e06013402]⟩,⟨2,0x23cfc16af238fd86a1a8,0x110110001112,[.raw 2 0x35d7f57 14 0x13602013701320130012f012e0a]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2306.length) := [(0x2200b9ea8aaed274b9b80,1,13),(0x4d2d4be79c8fdd5c7f6c,3,13),(0x800744fd48696c2f4ee,3,38),(0x32cce3d101ffda08cbb4,3,40),(0x3a1e5cd30641f4f91dba,12,43),(0xd9b3adb5eae38bcf43ec,13,13),(0x46d2fdae6932d9f882a,13,43),(0x78d2be6b1d1cadcb71c0,13,44),(0x7aef893d45edb6395434,13,55),(0x11524f64c23391e57ba6e,14,46),(0x1446b972cce57ca591da6,14,51),(0x120269d833dccdb0af43a,14,55),(0xca1b171fbb41cf64f8b4,16,16),(0xe29d6a9786accfa0f340,16,29),(0x2f1fc3d54b2dd2055852,16,43),(0x315a3cbe55cedadc597ce,16,45),(0x10ff522bdd1b7b64711c,18,43),(0x221b1e7103d49557a5fdc,18,52),(0xb65fc65a8f8d1f245cc,19,29),(0x23b0cb7484e9a37144f56,19,52),(0x1710afc19e3fad0ab0a94,20,48),(0x3739d2f2b85b602d5a1e,20,53),(0x1a6d85bd91ba9c210b156,21,46),(0x30c18cc4e2f93e7359c,21,55),(0x5ae987dbd84385b0b2b2,23,48),(0x774e5077d84cfd4e103c,24,24),(0x2a05765c9816e604a438,24,25),(0x9279e23f72fcaea419be,24,39),(0xc4798fb3d88f13c6ad4,24,43),(0x1a00b26b19ef85fc3c0c8,24,45),(0xb34079b5a2874a07f6a6,24,52),(0x17118f8676551503d814,25,25),(0x68588e8c7f48b4388be8,25,29),(0x399b651ab75b1360a444,25,44),(0x2cec4543e2f9aa3b84c6,25,46),(0x17bdf66ecc1cad189bf4e,25,55),(0xb028ceee624d26401494,26,46),(0x56957af2fc13bca405e4,29,30),(0x3c0d20354e3d8ad7564,29,32),(0xab69769cacbc4f6b4de,29,43),(0x7306dd404a0f8ee20480,29,47),(0x1c117c6c99f60e9f83bb8,29,53),(0xb0defd190bd46b0e8c,30,44),(0x94bf20ee1abfaf11a048,30,48),(0x5be1b54e0a357a6e2710,31,31),(0x445a729c7e30407c7ddc,31,53),(0x105a676d451175d774aee,32,44),(0x50689af0fae981f87410,32,54),(0x2396d0319209832d2794,33,36),(0x1aaf293b0a25b17443214,33,44),(0x3797f6b88e344f9b7432,36,38),(0xb3e654f2b5eab6981082,36,43),(0x59d8e18cf68afcbe08b,38,53),(0x48435ab35805eba5852e,38,55),(0x1466fdb632532e680d002,39,39),(0x43bb14ce534ad6908c0,39,40),(0x1432ae32779ab4a6ebc,40,44),(0x75ecdc0dc06fef5fa1b,40,45),(0x8d65c67eb7db37271c5,40,52),(0x15cd2856cb4f4f552a9b,40,53),(0x18f673826d3cb1c5e2ab,41,44),(0x256b3360a6fa76f36dda,41,48),(0x24a1991d43113586bf90,41,55),(0x2ea496d0af075e34d88f,42,48),(0x2e211f9b5cefce00701a,43,44),(0x481cf14b66931e08ff48,43,46),(0xcd19e6c6273ee0a304f,43,51),(0x6d07115fbea8484a25d3,43,55)]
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
theorem conclusion : AffineWireTree.Solves t2306 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2306

namespace W113Vega13.C08.N2311
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2311
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2311.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 31 → CachedRows.Data := ![⟨2,0x14049ac45307dd6000877e62,0x1001100111200,[.raw 2 0x1f5f57f 19 0x534052f011d011b0118011401120a0f013202]⟩,⟨2,0x63a3356cf54a242de94815ec,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12f020132020904]⟩,⟨2,0x78cd63b848addf166fe19fe8,0x110110200100,[.raw 2 0x35d7fdf 31 0x1390130012d06323b1934142e052d012b2822021d161902160c1232033717]⟩,⟨2,0x1df101806812b74d4b435c0,0x2000100111100,[.raw 2 0x3fdf55f 10 0x12f020133012e012c06]⟩,⟨2,0x6927908d640a1f2a5efb4c52,0x110101001210,[.raw 2 0x35ddf77 19 0x13b021e391e34012b012a01260a1a0c19370f]⟩,⟨2,0x47b8d71791030424ddcb105e,0x120101001110,[.raw 2 0x37ddf57 13 0x13b02192e012b012632221909]⟩,⟨2,0x1ecdd79c2dce1270d74abeea,0x1001010110201,[.raw 2 0x1f775fd 19 0x1e391e34012b012a01260a1a0c19370f013b02]⟩,⟨2,0x48ece5313ead8854bbf36530,0x1001102111000,[.raw 2 0x1f5f57f 10 0x12f012e012c06013202]⟩,⟨2,0x5a758bd6d70d5252fe2d1e4,0x101101211000,[.raw 2 0x375dd7f 11 0x12c02192d012b012a1907]⟩,⟨2,0xb28ef30153d430705bdbc22,0x101102111000,[.raw 2 0x375f57f 10 0x12c020132012f012e06]⟩,⟨2,0x6bc65d0b808df392b5185d0,0x1001001211011,[.raw 2 0x1f7dd75 31 0x323b1934142e052d012b2822021d161902160c123203371701390130012d06]⟩,⟨2,0x5ba15d535b2f79d158c0874,0x120110101100,[.raw 2 0x37d775f 29 0x1380130012d06193b1e353c343c2e1e2d012b02210c1d0c130c0d5a15]⟩,⟨2,0x431ad76607e93b46a9447c,0x110101000211,[.raw 2 0x35ddff5 13 0x193b012b012a19070134020704]⟩,⟨2,0x59a01026647f11a9ebf6540e,0x1020110100100,[.raw 2 0x1fd77df 14 0x1390130012f012e012d0a013a02]⟩,⟨2,0x2e8b3e9bd0e572c699fbcee,0x110101020011,[.raw 2 0x35ddff5 13 0x193b012b012919070134020704]⟩,⟨2,0x7471fb1228bdf29f23804dac,0x110101020001,[.raw 2 0x35ddffd 21 0x193b193519331930012b0128320d01340207020106]⟩,⟨2,0x126e8aee8c749c349b026c2a,0x120101010001,[.raw 2 0x37dddfd 19 0x193b193519331930012b0128320d012d020904]⟩,⟨2,0x16972eba7c8fcf6a9fb1fd88,0x120101011001,[.raw 2 0x37ddd7d 19 0x193b012b01281907013401330130012e01270a]⟩,⟨2,0x27dc30c113ef03feeb433cbc,0x1210010000111,[.raw 2 0x1df7fd5 6 0x13302012c02]⟩,⟨2,0xd289cce8844b013a348cdb0,0x1012010000111,[.raw 2 0x1df7fd5 12 0x1390134012e020108012c02]⟩,⟨2,0x69d063f8cb41072e090efa6,0x1010010201111,[.raw 2 0x1df7f55 23 0x2932d082b032a281f28160a1528120a1002ac11013002]⟩,⟨2,0x89d3e1d85304f84421b04,0x1012010001111,[.raw 2 0x1df7f55 10 0x1360134012e06013002]⟩,⟨2,0x123575404bfc6706cc79cdc0,0x1001010121100,[.raw 2 0x1f7775f 13 0x134020704193b012b01291907]⟩,⟨2,0x302fa12967c9b158038f4e,0x1110010000211,[.raw 2 0x15f7ff5 23 0x13302053b053514340a300527041f021b021902170f13]⟩,⟨2,0x2bf16c8a6cc38e8be9738654,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0x24dd9ecc69b975bd40692ae,0x110210001111,[.raw 2 0x35f7f55 10 0x136020130012f012e06]⟩,⟨2,0x3588d471135b7966a241600a,0x1021001010011,[.raw 2 0x1f7ddf5 29 0x193b1e353c343c2e1e2d012b02210c1d0c130c0d5a1501380130012d06]⟩,⟨2,0x15c377c664c82ca376bcd074,0x121001011011,[.raw 2 0x377dd75 14 0x13a0201390130012f012e012d0a]⟩,⟨2,0x2487802e30d4539322d10552,0x2111011000011,[.raw 2 0x3575ff5 10 0x133012e012c06012f02]⟩,⟨2,0x18eb9f501bb8b01f2d41fd6,0x110110000102,[.raw 2 0x35d7fdf 27 0x13902323b1934142e052d012b2822021d161902160c1232033717]⟩,⟨2,0x1585560b7ad253ff8bf5640,0x1101010121110,[.raw 2 0x1777757 14 0x1340133012c020702010a013502]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2311.length) := [(0x24a2eea136f9cb9b126a03e6,1,42),(0x5bf14012c16f95259c752fe2,3,43),(0x46949597f556f8d8c3f94400,13,18),(0x73381b5d621e534fccc5a76,13,43),(0x10f299e2e9a0c48d65c3b6,13,46),(0x1269aca21b9fdc5a6a2d13818,14,51),(0x18b032d2b189ae5f0a202918,16,32),(0x9c559839eb7dcbf75ffc8b7c,16,35),(0xaf43d624cd64547835bdc00,16,40),(0x1a38474cb46b4ff6e7bd446,16,43),(0x1f382250bb3d119b869fefb38,16,47),(0xed2c5b8d82f4eaeae15a8e8,18,43),(0x3b94d3eea5b8739228a2c4ba,18,48),(0x7894b64a9eb05efe61cc19d0,19,25),(0x3af962fe1faf1a561f9557e2,19,48),(0xa8ee1d7c5988b6cb3c08468,19,51),(0x2305e7b78dae1bb99784b5f50,19,52),(0x654ec2fa0b07aa5121bceb34,20,25),(0x18520b5ddd4780dff624b0f2c,20,35),(0x240a0f0a329e63600233d0aa,21,46),(0x9e299a732f5104e9509e6490,22,46),(0x1c0388a324e3a3414082bebc2,22,57),(0xbb18592834f03fcb072a13f4,23,45),(0x1048edfd1cd1778443b5be970,24,35),(0x15152bccf4befb7d5a3cee62,24,43),(0x266884cb559b5108cb729fe72,24,52),(0x97c39f6bdbcbf16ace79668c,25,25),(0x6e03a28064c06e31897502,25,42),(0xe15a943bee822d5c467de22,27,52),(0x44bfdfbe8aed699426652072,28,48),(0x3dbd130fdcb1bb9b36e4564,29,38),(0x135f65791c4622281f584031a,29,50),(0xe88be0c3f4eebb32d7916550,29,53),(0x30543544dcbbe72bb3cc6250,29,59),(0x141fb9a67d8be8518584ab64a,30,57),(0x5161cb830eac801d93d7ee8c,31,52),(0x1ab93b05c26b5305e879eab30,32,36),(0xad8afe460fc8a3591487a292,32,57),(0x1b06ff8b0e57c94e8743ed5e0,33,48),(0x1b5ed207e93d6f8ba1b35a67,38,46),(0x2da8b01c734a3963c145cef,38,57),(0x2ffbea79606eb0943db173,40,40),(0x712250b6ab600046339ece,40,43),(0x1dec4e0973a89d3d793e78ea,40,48),(0xf69d5530671a4d591d4104b,40,52),(0xc87b72fc047c27b73a67573,40,53),(0xcb6285bce621b1ba51c9a1e,40,56),(0x10453bd1daa64968a517071,40,57),(0x23954d18e7a7490a54bcd13,41,52),(0x253e3ce3a1a646f019e6f3d1,41,57),(0x18ff09786cbc42469e4230df,41,59),(0x48142f06a1e954334d595,42,45),(0x2602ea38aeb7fa5763b989ff,42,48),(0x184b4083c939cf4be5534c8,43,43),(0xbda96937967b74aae35b8e8,43,46),(0x1a2f6a8af516f6a11d76d6a3,43,51),(0xbe14d42ea29ab5a57c3650c,43,52),(0x1d5f77883b049f47a658d7a5e,51,51),(0x165a9de440b1390ba38f1eb7a,52,54),(0x55a314b13c5bb91d1e79928a,53,53),(0x3f2fb0859a14fc789bb30bc8,57,58)]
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
theorem conclusion : AffineWireTree.Solves t2311 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2311

namespace W113Vega13.C08.N2312
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2312
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2312.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,23363,0x1001100111200,[.raw 2 0x1f5f57f 19 0x534052f011d011b0118011401120a0f013202]⟩,⟨2,0x1911b,0x1001020110001,[.raw 2 0x1f7f5fd 8 0x13b020137020304]⟩,⟨2,0x1e11d,0x1001102111000,[.raw 2 0x1f5f57f 10 0x12f012e012c06013202]⟩,⟨2,16222,0x120110101100,[.raw 2 0x37d775f 25 0x1380130012d06013a0235023401330130022e020c04010311]⟩,⟨2,23001,0x1000100121100,[.raw 2 0x1fdf75f 10 0x12f02013b013a013706]⟩,⟨2,95860,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12f020132020904]⟩,⟨2,85175,0x110121001110,[.raw 2 0x35ddf57 8 0x137020304013b02]⟩,⟨2,0x2c4e4,0x1020110100100,[.raw 2 0x1fd77df 14 0x1390130012f012e012d0a013a02]⟩,⟨2,7883,0x20110101110,[.raw 2 0x3fd7757 14 0x12702013501340233012e022c0a]⟩,⟨2,7614,0x111211000011,[.raw 2 0x3575ff5 10 0x1360130012e06012f02]⟩,⟨2,46624,0x110101020001,[.raw 2 0x35ddffd 14 0x1350133012c0601340207020106]⟩,⟨2,71723,0x2110010000111,[.raw 2 0x35f7fd5 10 0x13302012f012e012c06]⟩,⟨2,48216,0x2110010001111,[.raw 2 0x35f7f55 12 0x1330203040130012f012e06]⟩,⟨2,60927,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,26337,0x111011020011,[.raw 2 0x3575ff5 10 0x13b013a013706012f02]⟩,⟨2,79731,0x1121001010001,[.raw 2 0x177ddfd 14 0x13501340233012e022c0a012702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2312.length) := [(10906,0,0),(19070,0,1),(19762,0,2),(20375,0,3),(21752,0,4),(19731,0,5),(18797,0,6),(19629,0,7),(20305,0,8),(18996,0,9),(20100,0,10),(20023,0,11),(19470,0,12),(10636,1,1),(20148,1,2),(19667,1,3),(19226,1,4),(20730,1,5),(21251,1,6),(20895,1,7),(19870,1,8),(20900,1,9),(19772,1,10),(19643,1,11),(20836,1,12),(53873,1,45),(0x4648c,1,48),(0xea872,1,51),(0x1d6f56,1,52),(0x75275,1,53),(0x2a1cf,1,57),(10389,2,2),(20253,2,3),(19608,2,4),(19750,2,5),(20363,2,6),(19801,2,7),(20002,2,8),(20944,2,9),(20662,2,10),(20521,2,11),(19734,2,12),(0x35dfcf,3,3),(20269,3,4),(19941,3,5),(19688,3,6),(19862,3,7),(20502,3,8),(19848,3,9),(20487,3,10),(20540,3,11),(19785,3,12),(0x316f0,3,24),(0xa8ffe,3,29),(0x197cfb,3,36),(24292,3,43),(10905,4,4),(20003,4,5),(18767,4,6),(19893,4,7),(20471,4,8),(18746,4,9),(19886,4,10),(19661,4,11),(19472,4,12),(10448,5,5),(20378,5,6),(20855,5,7),(20473,5,8),(19914,5,9),(19626,5,10),(19375,5,11),(20398,5,12),(10863,6,6),(20578,6,7),(19363,6,8),(21324,6,9),(20023,6,10),(20492,6,11),(21509,6,12),(10443,7,7),(20279,7,8),(20149,7,9),(19621,7,10),(19322,7,11),(20499,7,12),(10526,8,8),(19509,8,9),(20138,8,10),(19607,8,11),(19360,8,12),(10838,9,9),(20530,9,10),(20599,9,11),(20526,9,12),(10383,10,10),(20847,10,11),(19746,10,12),(10942,11,11),(20859,11,12),(0x164620,11,52),(11019,12,12),(17160,12,43),(0x2d79c5,12,52),(0xe5cc9,16,35),(2357,18,43),(90092,18,55),(95824,19,45),(0x4c842,19,48),(17331,19,51),(9184,19,52),(0x3dbb6,19,55),(67946,22,48),(0x139222,24,35),(0x6b81a,24,52),(0x24c01,24,53),(0x21677,25,46),(0x3d004,25,52),(22133,29,43),(76791,29,44),(0x554a0,29,50),(13320,29,53),(0x26ff6,29,55),(0x73e59,31,48),(0x27b06,31,55),(0x39322,31,57),(0x183bd9,34,36),(0x5677f,34,45),(0x10232b,34,48),(0x49e58,34,51),(0x37682,34,55),(0x164e56,35,36),(0x3f401,35,46),(0xbe54b,36,44),(0x1b1480,36,47),(0xd3793,36,52),(0x3b04a,36,53),(0x5c1db,36,56),(29418,42,48),(1534,42,55),(699,43,43),(0x1e9a9,43,44),(63206,43,46),(95966,43,51),(39085,43,52),(39442,43,59),(2911,44,47),(0x838bf,45,46),(0x11b22a,45,57),(0x2d3ab,46,50),(0xdcb8c,46,59),(0x5d183,47,47),(0x46b17,47,59),(0xc492f,48,52),(0x72bb4,48,53),(0x26b23,50,57),(0x647c3,51,51),(0xc4451,52,59),(56858,53,54),(0x1ed88,53,57),(0x1da94,54,55),(41957,55,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(762,![12,-9,-23,3,13,2,4,-1,-8,-23,-10,24,40]),(1275,![5,-19,19,9,-7,-29,1,-28,-15,18,24,40,-2]),(667,![28,-28,-5,16,29,-4,-40,-11,24,-31,6,-4,-32])]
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
theorem conclusion : AffineWireTree.Solves t2312 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2312

namespace W113Vega13.C08.N2313
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2313
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2313.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 25 → CachedRows.Data := ![⟨2,0x2ef9bcfc253ef727ba04,0x1000210100100,[.raw 2 0x1ff77df 29 0x13a02322c01281e210a1f3e1d0a1a0a1614140a12140d01d20301cd17]⟩,⟨2,0x7c746c5815ecd69c9d0,0x1000210101100,[.raw 2 0x1ff775f 25 0x13a02030401290a21201d051c051b051a05140511050d6913]⟩,⟨2,0x1b4023d1590e6350a60c,0x1001010121100,[.raw 2 0x1f7775f 12 0x1340207040135020b020106]⟩,⟨2,0x11a6fb9190ca4b1cc0a0,0x1001010121110,[.raw 2 0x1f77757 12 0x13402070201060135020b04]⟩,⟨2,0x2b5141433649f57de738,0x1000110200100,[.raw 2 0x1fd7fdf 29 0x13a02322d642c012b01be2314210a1f261d1e160a12140d2803019117]⟩,⟨2,0x38f21237639df3febde8,0x2000100111100,[.raw 2 0x3fdf55f 8 0x12f02012e020b04]⟩,⟨2,0x92f0220693775c09cdc,0x120110100100,[.raw 2 0x37d77df 20 0x1390130012d0601350134012e020b020302010c]⟩,⟨2,0x1080a005ea1ba9861880,0x100102110100,[.raw 2 0x37df5df 12 0x1320130012f06012e020304]⟩,⟨2,0x8a7d375c0d9547a7186,0x20110101110,[.raw 2 0x3fd7757 12 0x1270201350134012e040b08]⟩,⟨2,0x14350d35f4990c5502d2,0x1001102110000,[.raw 2 0x1f5f5ff 12 0x130012f012e060132020304]⟩,⟨2,0x159be426dd758428d0d2,0x101102110000,[.raw 2 0x375f5ff 12 0x130020132012f012e020308]⟩,⟨2,0x104f02859237b57bc2e2,0x101101210000,[.raw 2 0x375ddff 23 0x1300202932d082b032a281f28160a1528120a1002ac11]⟩,⟨2,0x36f2c24b93e3b0865e70,0x1001200110001,[.raw 2 0x1f7f5fd 25 0x283a1434142e012b2822101d02140a121e032d130137020304]⟩,⟨2,0x179bfcc06cf92ab9eea6,0x1000110100210,[.raw 2 0x1fd77f7 29 0x13a0201040538053514340a32052c021f021d021c020e020d0a030f17]⟩,⟨2,0xf193e8984e51a305b14,0x1020010101110,[.raw 2 0x1ff7757 37 0x12d02643901af3802933502933401af30042b0b28082602ac1d281c281b28126e0e08e51b]⟩,⟨2,0xecc9ba4e059faee32e8,0x1021010100110,[.raw 2 0x1f777d7 18 0x13401330130012e01270a0135020b020306]⟩,⟨2,0x359d27331714063ebd32,0x120101010001,[.raw 2 0x37dddfd 10 0x135020b04012d020904]⟩,⟨2,0x141645be7061027d51c,0x120101011001,[.raw 2 0x37ddd7d 18 0x135020b020306013401330130012e01270a]⟩,⟨2,0x613b5712764a2871bb2,0x1012010000111,[.raw 2 0x1df7fd5 12 0x1390134012e020108012c02]⟩,⟨2,0x15486caf6fd485ff0bfc,0x1110010000112,[.raw 2 0x15f7fd7 32 0x13302503a0a352d342d2e412c022b4623141f1c1d061602120182031401371b]⟩,⟨2,0xb3c4481d1774b6cb7da,0x1021000110001,[.raw 2 0x1f7f5fd 16 0x1350134012e0222020b0a0137020304]⟩,⟨2,0x8973af623b099235030,0x1001000111201,[.raw 2 0x1f7f57d 21 0x2ac34092b042a281f321628120a1102c50f013702]⟩,⟨2,0x84084bba83db7a8aeaa,0x110201011001,[.raw 2 0x35fdd7d 14 0x135020b020306013a0209020106]⟩,⟨2,0xe00d9fe04207e744346,0x2011011000011,[.raw 2 0x3d75ff5 8 0x12e02012f020b04]⟩,⟨2,0xa339732f5f3a82214bc,0x1121001010001,[.raw 2 0x177ddfd 12 0x1350134012e040b08012702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2313.length) := [(0x5cb8a76c226a156bbf32,3,38),(0xb158cbe86a5588fe68,3,43),(0x3fd3c9410a1bedaee030,13,14),(0x3434891a157b1d6564cc,13,25),(0xd1fa5efe90dc9d3c28c,14,14),(0x8ac1046f739094c1fb8,14,25),(0x5b25700ba5e33bb03ef0,14,51),(0x2e198de83375f88b10a,15,43),(0x1586657241bf2d2681fc,16,16),(0x125e0440d26eeb8139b8,16,19),(0x1225a0027bb6305fdfd4,16,32),(0x637df5cdf907fa77190,16,43),(0x156d473cb1734663288,17,43),(0x7341233fb48e7f65e50,18,43),(0x1062649051db3e826590,19,19),(0xfc3bf2984e14e7750e32,19,52),(0x469f0b5a0c6b8cb64668,20,48),(0x80abaa05d8be010fcaca,20,58),(0x2a4c16fc53f593c7e4ec,22,22),(0x5e1d794a1b2fa3c79070,22,46),(0x470c0d5993b015fcfec,23,43),(0x3d0c0f66f9df250b8c5a,23,58),(0x1908536abdb69e84238cc,24,35),(0x300436a7d3f70a30776,24,43),(0x67b4e89c681cfc20490,25,25),(0xc704409093787f51720,25,26),(0x6d0be902486c1cc3cd7a,26,52),(0xa80f4c1e26bfdd72f4bc,27,35),(0x62c0140ac53b43066320,28,29),(0x473c9ca4f8d62e881f4,29,29),(0x2571a345813aca13d8e0,29,48),(0x9d9eac1192c386766110,29,53),(0xe322fec96b29f4b815c,30,30),(0x1ee1b44dbd836cf14a78,30,31),(0x415378849ae444373688,30,55),(0x114216d2405d3143f8b8,30,58),(0x1605fefdcfb28c6ce6d0,31,32),(0x3d58dadae5b81a39fdc,31,43),(0x68ea601edf4ba76b2cfa,31,48),(0xf0e3d181d8d06363a76,32,47),(0x391d4fe442f6a711a308,33,35),(0x2b6fbba99c6d01282ec6,33,48),(0x19b0a4c5759766a65ad4,33,58),(0x1e6106e1bcda36270d64,35,38),(0x2352167c694ca9ed7300,35,40),(0xfbc1553fc8e46a34e6c,35,41),(0x15439be7d787b2dee5ca,35,42),(0xa3433ff9b88756d528a,38,44),(0x608fa8c5a75f0e7cdb7,38,52),(0x2041e3ef7d74bef2a2e8,38,58),(0x1d5e096c12751cd59c8a,39,39),(0x94afa0c7f7b392ae5b,40,43),(0x40200b2e02dab01eb,40,44),(0xd4c0c3691f0da50133a,40,46),(0x13ac0c6d6b345fb4211,40,48),(0xf7b26c4302f18c392bc,40,52),(0x638aa201cb7360de9b4,41,44),(0x115c899202ac97a61f38,41,48),(0x5bdf7dacd0e0f18bad4,41,52),(0x6d640db6a2d010e3bf7,41,58),(0x2fd4889c15ecbad4f31,42,44),(0x1f239c85b64908609750,42,52),(0x129d347643b1f8b637ab,42,58),(0x2dbe0c25f0f17d45d0d,43,47),(0xc6974713af0465a8585,43,51),(0x8165148608dab5017ec,43,52),(0x404ddcc53df8f77b0d5,43,58)]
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
theorem conclusion : AffineWireTree.Solves t2313 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2313

namespace W113Vega13.C08.N2314
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2314
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2314.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x5d276b3e4a5b8793df2,0x1001100111200,[.raw 2 0x1f5f57f 19 0x534052f011d011b0118011401120a0f013202]⟩,⟨2,0x5ff4166d6f943d3a9d2,0x110110201100,[.raw 2 0x35d7f5f 15 0x1380130012d061939012b012a1907]⟩,⟨2,0x824b2bd16104f5e51c,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0x2116740e95d710786c6,0x1001102110000,[.raw 2 0x1f5f5ff 14 0x130012f012e0601390138013206]⟩,⟨2,0x30be8e6759cb52d9ec,0x1001102111000,[.raw 2 0x1f5f57f 10 0x12f012e012c06013202]⟩,⟨2,0xdea242acd86b8d5022,0x2000100111100,[.raw 2 0x3fdf55f 10 0x12f020133012e012c06]⟩,⟨2,0x1f74b5ffc7e8cfdaebc,0x1001001210011,[.raw 2 0x1f7ddf5 15 0x1939012b012a190701380130012d06]⟩,⟨2,0x13722c117e0c4dbd570,0x121101010001,[.raw 2 0x375ddfd 38 0x3a93803a93503a93402c530082b042a1528082603cc1d281c281b281101aa0e0d8b1b012d02]⟩,⟨2,0x29df1e112fae70d933e,0x120101010001,[.raw 2 0x37dddfd 12 0x1350133012c06012d020904]⟩,⟨2,0x2294995355c3606db4e,0x110101020001,[.raw 2 0x35ddffd 14 0x1350133012c0601340207020106]⟩,⟨2,0x2242108eb56373f8db8,0x2110010000111,[.raw 2 0x35f7fd5 10 0x13302012f012e012c06]⟩,⟨2,0x1db5fc8723b3a842a66,0x1210010000111,[.raw 2 0x1df7fd5 6 0x13302012c02]⟩,⟨2,0x7e51587120862eca4c,0x1012010001111,[.raw 2 0x1df7f55 10 0x1360134012e06013002]⟩,⟨2,0x1c61be5ba3f55f9d0e,0x111211000011,[.raw 2 0x3575ff5 10 0x1360130012e06012f02]⟩,⟨2,0xcfc7562d32eedcd7a4,0x1010010200111,[.raw 2 0x1df7fd5 11 0x192d012b012a1907012c02]⟩,⟨2,0x12a792e79f940731564,0x1001000111201,[.raw 2 0x1f7f57d 21 0x2ac34092b042a281f321628120a1102c50f013702]⟩,⟨2,0x100603cebce8671a076,0x110111020011,[.raw 2 0x35d5ff5 33 0x323901c837192c0b2b012905281927281f281d1e190a183210140d02931b013402]⟩,⟨2,0x20a91e18aa274c3488e,0x1021001010011,[.raw 2 0x1f7ddf5 29 0xa390a3505340533052f052e041d0216020e020d141501380130012d06]⟩,⟨2,0x129a5df000105582446,0x110101020011,[.raw 2 0x35ddff5 34 0x6e3905377335643305326430052b04202e1f321d06133210040d01fa1b0134020704]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2314.length) := [(0xf399492f0d8f700046,3,43),(0x2a60f13a9cadc61e0cb8,11,29),(0xa2e21c6101986c2f2c,13,29),(0x5d3c47184a8bfb8c436,13,46),(0x4bec289ce405d828b8,13,51),(0x116aa167eaaec0fd91f0,13,52),(0x8c2bb8d0ff4ccdcdb30,13,53),(0xf43dba305ebb7c6df5c,13,56),(0xb1e8d4a59f99af5494,14,51),(0x2c5a99b1814d023c94c,16,16),(0x13b08ab5e1e7f320a2,16,40),(0x44266c09e8b7e53a7da,16,44),(0x19ea324e41d55394b08,16,45),(0x135ce3898e208f7ede0,16,53),(0x5c41db74ad45e584a8c,16,56),(0x6195ebf44ec4374e986,17,57),(0x13114a52a27480a6c20,18,43),(0xa2cac8454293311e406,18,51),(0xb0b097393f426f7a058,18,52),(0x6a26c8cecaafce4b976,18,55),(0x7bc36a84700c2fec5c0,19,52),(0x1279e4773c3a9123209a,19,57),(0x1109444869ace9ff806,22,46),(0xbca77c67cd249885548,23,57),(0x206318fa2e1b0ca5a1c,24,25),(0x9a892b4d40fa6c758c,24,43),(0x8dc75478264dd5d15cc,24,48),(0x129d151bb4bbab85f61e,24,52),(0x6651a2ea753a9fd0ff4,24,53),(0x33a17d7512d62a1c6d0,24,57),(0x2ed99a1e6194b14f4b8,25,25),(0xe9ec88fb69eda46c28,25,31),(0xa754654e3435528ea4c,25,46),(0x1bff64788b8d09ec88c,25,52),(0x86741bf8e34cd04c8,25,57),(0x16e38d6d07a80bac530,26,46),(0x47fe67a84ed3344519e,28,48),(0x19caed5315624c03302,28,56),(0x34892732c23742b2c,29,40),(0x4e6490b5ce0d2bf5ad2,29,48),(0x47070cfcaff7ca6b84a,29,51),(0xa8fc542a40edbe693dc,29,53),(0x288d4d30411f575f1a,29,56),(0x8f88899e9f171d47554,30,36),(0x9b251491d22c4e9c186,31,50),(0x99fdf039d9435515ba6,31,57),(0x5c94b63a1ac8e744fa,32,44),(0x3fe607786bf25e0f264,32,48),(0x11cc0f95cbe81d34a108,32,56),(0x75a659db3992f073fc4,33,57),(0x80c926d6bff4a751114,34,34),(0x35f2eb730a77ffcbbe8,35,56),(0x3422e94bf787f0ec472,36,43),(0x1de97d22e87ff4fd0576,36,55),(0x5509566eff1efca629,38,57),(0xddb7ca9ccecc59ee146,39,46),(0x164e9154d3c667be0969,39,53),(0x71c1f3152bb922f4e,40,45),(0xdcffaca8382852b17a,40,56),(0xc39974898204c8076c,42,48),(0x373ded6231a7cd617d,42,57),(0x9617bba67cd9b60e9,43,43),(0x1684aaee7bbcb7d3819,43,46),(0x59594faf525f02d50c,43,57),(0x132348dc43acae48f856,44,53),(0x13612515d6a2f7ef519e,45,56),(0x2ce58d7bbadae473565,46,46),(0xe36fbdb54aeac446bd4,46,50),(0x1eb5992744522a28596,47,48),(0x1853e5b3a286197b0303,47,55),(0x12952749eeb190778a4b,51,51),(0x2e4f850b18c3280449,53,53),(0x4331a93f5a1d8de1089,53,55)]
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
theorem conclusion : AffineWireTree.Solves t2314 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2314

namespace W113Vega13.C08.N2316
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2316
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2316.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 27 → CachedRows.Data := ![⟨2,0x19bd6a17480f22b8ac14,0x1001100111200,[.raw 2 0x1f5f57f 19 0x534052f011d011b0118011401120a0f013202]⟩,⟨2,0xc387ee73fb02b830c64,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12f020132020904]⟩,⟨2,0x11da8c5c0f27792ca0cc,0x1001102110000,[.raw 2 0x1f5f5ff 12 0x130012f012e060132020304]⟩,⟨2,0x163b9f63c0d110c6240,0x1001102111000,[.raw 2 0x1f5f57f 10 0x12f012e012c06013202]⟩,⟨2,0x12173ccd4f0c07bf1a4,0x201101110000,[.raw 2 0x3f5d5ff 8 0x130020133020304]⟩,⟨2,0x345babd4194d04f13900,0x1101001010021,[.raw 2 0x177ddfd 10 0x1390133013006012702]⟩,⟨2,0xdd3d6951c6ecbd6ba0c,0x1210010000111,[.raw 2 0x1df7fd5 6 0x13302012c02]⟩,⟨2,0x5d1f53d00eed9e443a,0x1010012001111,[.raw 2 0x1df7f55 10 0x1390132013106013002]⟩,⟨2,0x568b4cadec59c4b85f6,0x1210010001111,[.raw 2 0x1df7f55 8 0x133020304013002]⟩,⟨2,0xf7168860d681b2b75f0,0x1110010000211,[.raw 2 0x15f7ff5 21 0x133020538053514340a300527061f021b02170f11]⟩,⟨2,0xc9c58eb39f73e5cb8c,0x1001000111201,[.raw 2 0x1f7f57d 21 0x2ac34092b042a281f321628120a1102c50f013702]⟩,⟨2,0x9e6598229aef71e2724,0x2000100111100,[.raw 2 0x3fdf55f 10 0x12f020133012e012c06]⟩,⟨2,0x9e04f0c3f729b6606d8,0x1000200111100,[.raw 2 0x1fff55f 10 0x12f0201360130012e06]⟩,⟨2,0xd5e7d25b7d0ee081620,0x120101010001,[.raw 2 0x37dddfd 12 0x1350133012c06012d020904]⟩,⟨2,0xa4a300325d2aa9c41c,0x2110110100100,[.raw 2 0x35d77df 10 0x1330131013006013902]⟩,⟨2,0x275d13d5e86afbf3630,0x120100111100,[.raw 2 0x37df55f 21 0x1370136023502340233012d032c02220211012e02]⟩,⟨2,0x7308f34896e4b98d9f4,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0x5062ee869deff926520,0x2001001011011,[.raw 2 0x3f7dd75 10 0x1390201330131013006]⟩,⟨2,0x16bb507556a933daba4,0x1010010200111,[.raw 2 0x1df7fd5 11 0x192d012b012a1907012c02]⟩,⟨2,0x644b7ad5f7db7735958,0x10110101120,[.raw 2 0x3dd775f 10 0x1270201390133013006]⟩,⟨2,0x501d8fe0e40a762aa60,0x1010010201110,[.raw 2 0x1df7f57 11 0x12d02192c012b012a1907]⟩,⟨2,0x84fef1c2e69934e8458,0x110112100100,[.raw 2 0x35d77df 10 0x1320131013006013902]⟩,⟨2,0x82bf6894b9ae67751fc,0x110111020011,[.raw 2 0x35d5ff5 31 0x19394637142c042b0229012814270a1f041e021d02180a100a0d641b013402]⟩,⟨2,0x382d7550905358b88,0x111211000011,[.raw 2 0x3575ff5 10 0x1360130012e06012f02]⟩,⟨2,0x707283d866e4e44918c,0x112111000011,[.raw 2 0x35d5ff5 10 0x1360130012e06013402]⟩,⟨2,0x7e811af192ec35551ac,0x1001010121110,[.raw 2 0x1f77757 16 0x1380136013402070801350133012c06]⟩,⟨2,0x148740f4e2d19c60550,0x110101020011,[.raw 2 0x35ddff5 33 0x1e390f38283505331e322330022b0220081f141d02122010020d5f1b0134020704]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2316.length) := [(0x652ad5e39846aadddb0,7,40),(0xd53ee3e092bb5175e7c,7,42),(0x1d6622e9c0436718f858,13,46),(0x3d74b74097d4abaa8040,13,57),(0x1b84b79021ecb70835c,15,43),(0x6fd1d63dfe9a432788,15,52),(0x19cbfcf5f22447b861a0,16,16),(0x3ba7eddcc45321cbe60,16,43),(0x20dac92eaea4bf1ce28c,16,51),(0x1ec9edd4a4d325197204,16,52),(0xa539d56c27a13e49fac,16,57),(0x241b85f4bf27c1cdc2c,17,43),(0xbd0ddb0212cffb9b33a,17,48),(0x2293df5dcf7617b85e8,18,43),(0x5a53d53d6a9e87592814,18,45),(0x1795f34345e6f6b10c9a,18,48),(0x39cb382033cfd501f1b8,18,52),(0x21999f5520c53702665c,18,55),(0x2200bd0a4e645c17309c,19,48),(0x21b40a9238878e33820c,19,52),(0x7493d0595be6d591308,19,56),(0x109c94875f679558107c,19,57),(0x76ab118558b20721af0,22,45),(0x51982849011ab3830c8c,22,46),(0x1d34c5e021814be1f4c0,23,34),(0xba79740a0274f5c9774,23,39),(0x18bf983f5c8308d43914,23,48),(0xe2c58d62cfdca7f1ad0,24,24),(0x1862666d1346ddb4ea8,24,25),(0x12d0332eed371ace9d8,24,43),(0x3818e004d43efe7ce074,24,45),(0x13eec5b797be92139210,24,46),(0x501adc6a14c4cb2c8d54,24,52),(0x21c0e0959d3d9f3d27f0,24,53),(0x300e2c1a29a65da041bc,24,56),(0x1dc6854627daedf733d0,25,34),(0xf7ebca34f5a15772b8,25,43),(0x370c542cca71a5bd678,26,57),(0x7b14d3cc41dcb6402568,27,35),(0x1cb1b02f548a78562c0,27,46),(0x69b75362bdf9730784,29,40),(0x37c1f05f7b6f1fce52a4,29,48),(0x28753f35268b63e3d330,29,53),(0x50067b6fc57934464934,30,54),(0x1457a1ba675c845e1248,31,31),(0x6201167b671240f03828,32,44),(0x2f830b656086f2fbff5c,33,48),(0x5cb6a77910ef600230c,34,42),(0x660e4ddb48c3dbf2a28,35,42),(0x52c595a9e88982c9742,38,46),(0x70c4be783eda2eb7d14,39,40),(0x7950ce8615b43d36bc0,39,42),(0x1240ef8208dd6f426a8,40,43),(0x835fe11b8823e141722,40,44),(0x20237162c76fd02ff52,40,52),(0x92e26dc18c197bf62a,40,54),(0xb58743abb05b0ddab2,42,45),(0x4fe65fbdb04ea68f941,42,48),(0x4392995592205ce05a0,43,44),(0x164b17451317b25d1ca,43,47),(0xd82bb2a75ae5846a2b1,43,48),(0x1d38e3f61e070aad81e4,43,51),(0x12bf68f279a8684071d2,43,57),(0x6f81d65946fe6a61b284,53,54),(0x26865987cbd456541f4e,56,57)]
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
theorem conclusion : AffineWireTree.Solves t2316 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2316

namespace W113Vega13.C08.N2317
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2317
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2317.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x2be75,0x1001100111200,[.raw 2 0x1f5f57f 19 0x534052f011d011b0118011401120a0f013202]⟩,⟨2,9866,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12f020132020904]⟩,⟨2,0x1c58d,0x1001102110000,[.raw 2 0x1f5f5ff 12 0x130012f012e060132020304]⟩,⟨2,0x27313,0x110110201100,[.raw 2 0x35d7f5f 25 0x13902030402ac38082b032a281f28160a150a13281202c511]⟩,⟨2,37017,0x2000100111100,[.raw 2 0x3fdf55f 10 0x12f020133012e012c06]⟩,⟨2,28168,0x110101020011,[.raw 2 0x35ddff5 31 0x2d382835233305301e2c022b0220141f141d02121410020d5f190134020704]⟩,⟨2,36371,0x111211000011,[.raw 2 0x3575ff5 10 0x1360130012e06012f02]⟩,⟨2,0x1af9d,0x120101010001,[.raw 2 0x37dddfd 12 0x1350133012c06012d020904]⟩,⟨2,0x190e8,0x2110010000111,[.raw 2 0x35f7fd5 10 0x13302012f012e012c06]⟩,⟨2,12257,0x2110010001111,[.raw 2 0x35f7f55 12 0x1330203040130012f012e06]⟩,⟨2,41964,0x1210010000111,[.raw 2 0x1df7fd5 6 0x13302012c02]⟩,⟨2,41374,0x1001001210011,[.raw 2 0x1f7ddf5 25 0x2ac38082b032a281f28160a150a13281202c5110139020304]⟩,⟨2,46404,0x1021001010011,[.raw 2 0x1f7ddf5 35 0x373837356934193301822e142d012b16211e1d02160a120c100c0d01b91b0139020304]⟩,⟨2,32199,0x110111020011,[.raw 2 0x35d5ff5 30 0x64371935322c062b01281927141f141d14190a1728101e0d01af19013402]⟩,⟨2,30186,0x1121001010001,[.raw 2 0x177ddfd 14 0x13501340233012e022c0a012702]⟩,⟨2,14599,0x1001010121110,[.raw 2 0x1f77757 16 0x1380136013402070801350133012c06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2317.length) := [(8637,0,0),(14875,0,1),(16302,0,2),(15951,0,3),(17097,0,4),(15991,0,5),(15516,0,6),(16065,0,7),(15651,0,8),(16006,0,9),(16096,0,10),(16334,0,11),(15654,0,12),(9228,1,1),(16761,1,2),(16293,1,3),(16556,1,4),(16302,1,5),(16963,1,6),(15112,1,7),(17078,1,8),(15223,1,9),(15027,1,10),(14883,1,11),(16107,1,12),(8240,2,2),(16253,2,3),(15719,2,4),(15724,2,5),(16632,2,6),(15729,2,7),(15616,2,8),(16636,2,9),(16196,2,10),(17208,2,11),(16430,2,12),(8114,3,3),(15878,3,4),(16250,3,5),(16287,3,6),(16263,3,7),(16240,3,8),(16271,3,9),(16245,3,10),(16258,3,11),(16272,3,12),(6499,3,15),(0x10ae7d,3,18),(0xc6108,3,24),(0xb4995,3,31),(46129,3,33),(30934,3,43),(0x1a47f0,3,47),(0x18b0b5,3,51),(0x149286,3,53),(0x340489,3,54),(0xf808e,3,57),(8655,4,4),(15361,4,5),(16263,4,6),(15718,4,7),(16607,4,8),(15365,4,9),(16023,4,10),(15751,4,11),(15623,4,12),(8358,5,5),(16573,5,6),(17391,5,7),(16762,5,8),(16260,5,9),(16399,5,10),(15620,5,11),(15688,5,12),(8213,6,6),(15663,6,7),(16147,6,8),(16062,6,9),(15454,6,10),(15719,6,11),(16368,6,12),(8787,7,7),(16141,7,8),(16637,7,9),(16295,7,10),(15417,7,11),(16161,7,12),(0xa1f8d,7,46),(82044,7,52),(0x8dcaf,7,53),(8284,8,8),(15996,8,9),(15657,8,10),(14796,8,11),(16756,8,12),(8255,9,9),(16714,9,10),(17061,9,11),(15976,9,12),(8340,10,10),(16744,10,11),(16892,10,12),(9269,11,11),(16824,11,12),(0x18ff63,11,34),(22477,11,36),(0x76da0,11,53),(0x278f91,11,54),(8056,12,12),(0x655c4,16,52),(0x2d01b,16,53),(23080,18,43),(0x251ba,18,55),(0x106f7b,18,56),(0x52733,20,48),(0x253ef,24,35),(22837,24,43),(0x6af88,24,52),(0x75b91,24,56),(0x42933,25,46),(0x3b032,25,52),(13557,29,43),(0x2a4ac,29,44),(0x6e7ba,29,51),(13214,29,55),(0x20737,29,56),(0x381c2,31,44),(0x444d2,31,56),(0xcef12,34,48),(0x4eb3c,34,51),(19162,34,55),(0x26563,34,57),(0x7789f,35,54),(85760,36,43),(0x77f99,36,51),(0x698c2,36,52),(0x2a9567,36,57),(0x16ecfa,39,46),(0x5dadc,39,48),(31316,40,52),(2073,40,54),(1388,43,43),(27837,43,44),(98743,43,46),(32999,43,47),(22192,43,53),(0xfc535,44,48),(0x1d8162,44,53),(0x17f968,44,54),(0x118fe8,45,54),(0x2b17f,46,46),(0x30675,46,52),(1793,46,56),(0x169ce7,48,52),(0x1d853,52,56),(0xb9268,53,54),(0xa52c8,53,55),(0x3445f,53,57),(0xb2a6f,54,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(7,![13,25,16,0,-19,29,26,9,-22,6,-27,-22,-40]),(871,![20,-40,-4,0,-19,12,-9,30,-23,25,12,21,-6]),(937,![6,11,22,0,-5,-21,13,-27,-21,8,-4,40,0]),(34477,![1,0,-1,0,1,-4,3,1,-2,4,0,-4,2]),(1358,![5,-40,5,0,2,-20,-24,-10,-10,5,31,38,18]),(604,![38,24,-36,0,-9,-1,15,12,-40,39,-5,16,20]),(141,![1,19,-3,0,-40,-32,36,21,30,-6,33,32,-32])]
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
theorem conclusion : AffineWireTree.Solves t2317 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2317

namespace W113Vega13.C08.N2318
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2318
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2318.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 23 → CachedRows.Data := ![⟨2,0x16d137c265617235337c,0x1001100111200,[.raw 2 0x1f5f57f 19 0x534052f011d011b0118011401120a0f013202]⟩,⟨2,0x324503620a0f332e41bc,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12f020132020904]⟩,⟨2,0xbdbef562576da18ee0,0x110101020001,[.raw 2 0x35ddffd 12 0x135020b0401340207020106]⟩,⟨2,0x1169433d9103023b6974,0x1001000121100,[.raw 2 0x1f7f75f 27 0x134026430062b0129642701fa24321f141e0a1d0a18640d029315]⟩,⟨2,0x2eb5cef95e5503816808,0x1001102110000,[.raw 2 0x1f5f5ff 21 0xa360a24011d011b0118011401120a0f0132020304]⟩,⟨2,0x233df855f605e061b7b0,0x1001010121100,[.raw 2 0x1f7775f 27 0x1340207042d360535022b0221121f021e141d02131410020d3c15]⟩,⟨2,0x1336737964ec701ccc74,0x1001001210001,[.raw 2 0x1f7ddfd 23 0x2c536092b042a281f28160a15321202de0f0127020b04]⟩,⟨2,0x5c0fec518a5e5bc85e4,0x1001001211001,[.raw 2 0x1f7dd7d 32 0x4bf3619340b2b01280a21781f0a197816781204a60304d81501330130012706]⟩,⟨2,0x30e73d8e26ebbc1cb724,0x1101001210001,[.raw 2 0x177ddfd 29 0x1fa3601fa3301fa300b2b012604a6230a1301d2126e0e06a013012702]⟩,⟨2,0x252f8614f8080b5fe768,0x121101010001,[.raw 2 0x375ddfd 10 0x135020b020906012d02]⟩,⟨2,0x5eded062507a8fa0d3c,0x121101011001,[.raw 2 0x375dd7d 16 0x135020b020902030801360133012706]⟩,⟨2,0x218402c3a68f1c165d24,0x2110010001111,[.raw 2 0x35f7f55 21 0x1330203040a360a24011d011b0118011401120a0f]⟩,⟨2,0x10ae083b8a411217888,0x1210010000111,[.raw 2 0x1df7fd5 6 0x13302012c02]⟩,⟨2,0xcb46b273886f33a2798,0x110101020011,[.raw 2 0x35ddff5 27 0x2d360535022b0221121f021e141d02131410020d3c150134020704]⟩,⟨2,0x167a198175b8d23e9fa0,0x110110201110,[.raw 2 0x35d7f57 23 0x127020b0402c536092b042a281f28160a15321202de0f]⟩,⟨2,0x3fe1c7233069afcaf44,0x10110201110,[.raw 2 0x3dd7f57 29 0x1270201fa3601fa3301fa300b2b012604a6230a1301d2126e0e06a013]⟩,⟨2,0x1259c66a47969bfab4e4,0x1010012000111,[.raw 2 0x1df7fd5 10 0x132012f012e06012c02]⟩,⟨2,0x6e1cf134cf08298904c,0x2111011000011,[.raw 2 0x3575ff5 8 0x12e020b04012f02]⟩,⟨2,0xa5ae1cdf1ef6aa35cf4,0x1010010201111,[.raw 2 0x1df7f55 23 0x2932d082b032a281f28160a1528120a1002ac11013002]⟩,⟨2,0x10af191ced2707fd6090,0x1121001010001,[.raw 2 0x177ddfd 12 0x1350134012e040b08012702]⟩,⟨2,0x14c911b85426ee0691ac,0x10111001211,[.raw 2 0x3dd5f75 19 0x5350534061f021902140a0b01340133013006]⟩,⟨2,0xe9e6241392afc810dc,0x110111000211,[.raw 2 0x35d5ff5 21 0x3c32012a012946240a210a1f0e1b0a187811013402]⟩,⟨2,0x9d5cd7377bc88dbe264,0x110111020011,[.raw 2 0x35d5ff5 27 0x6430062b0129642701fa24321f141e0a1d0a18640d029315013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2318.length) := [(0xac18e0d2e7c458af7d0,3,18),(0x8321723e8d375e36a8a8,3,19),(0x4a6420d633bdc114fd40,3,38),(0x164abc703e41d5f9d250,3,41),(0xb5973fc56f87667e11c,7,42),(0xdf3469efaab102f4be8,13,18),(0x8e4f3809c192392b28,13,19),(0xfca9d79af9c788c2048,13,29),(0x9b078f53521031f4fba,13,43),(0x58078800d06ce235cb4c,14,51),(0x76a10d924cd45656eee0,16,16),(0x8005ea62b20cf5fbfb80,16,29),(0xd258251bcdf5880901e8,16,34),(0x4fe3da41cb0f4188f3e,16,43),(0xf9d99c7c5d17a52d6d4,18,43),(0xafbccb2931e3da70b830,18,44),(0x6aabd92107d156848ab0,18,50),(0x770a78f6dc755ac7d074,18,51),(0x4d64620b73f08697dd80,18,52),(0x51ecae42d7e5731ab17e,18,54),(0x2f6fbd5895db6863b8,19,43),(0x2085fedbf441c28d321c,19,52),(0x13f21f4b542fc16a5178c,19,54),(0xac9e03643315b2accf8,20,39),(0x8936185e9e6e56708ca,20,43),(0x4b45207b1fe5aa73de7c,20,48),(0x6133a3411f0f5ee805b6,20,54),(0xd9c0f2b6ca5831465774,22,46),(0x3b3f6e0c650268497428,22,48),(0x2898c20893d749a9692,23,43),(0x6f44c3c8c78801fe2f4,23,46),(0x314d0c9f68dd6abcf770,24,24),(0x3c7aca0e907f4997b6c8,24,34),(0x7c4e155f8669d86cc96c,24,39),(0x2ad4419a4a98d5be846,24,43),(0x4118198e51e2651a76d4,24,45),(0x40e2e840d35c1f686a3c,24,52),(0x12ff5e8981911a35234ae,24,54),(0x11e4dbfaa2f39ee94e70,25,34),(0xed2eb2baed4909f298,25,39),(0x3f001a53fd383fac0680,25,46),(0x8f2e937b5942c0820450,26,51),(0x6ed4bdb5ea5c67960ea0,27,46),(0x68085a168eb8e1a0c738,27,48),(0x50f0ffbb8055e6fe737e,27,54),(0x2e97ba5af43c3c7ac720,29,29),(0x2c93f60b5f5087955670,29,30),(0x60c626f1334657d5c04,29,43),(0x493f44eac325b2ec0fb0,29,44),(0x30317af01f6fa3d0efea,29,54),(0xfe8cf0e819b9bd66f8,32,36),(0xd468289861c73ab228,33,43),(0x2486970eab453d26f114,34,39),(0x240ad58d4289acf8124,34,40),(0x86f19ac8f652bb8e90,34,41),(0x38dcc730e7d4fe942d20,36,39),(0x6af771b294f3c8f8b722,39,39),(0x9b0977488fa84f704e,40,44),(0x6a0b14a10347f2a74fa,40,46),(0x8f40e9b31fb7c9454c,41,43),(0x475248b9903a448c1e0,42,48),(0x3874a99e29d3330d62c,42,54),(0x2209f23d1900c134b7,43,43),(0xac437a113343aa345ed,43,44),(0x7e599e0bdbddc5deffc,43,47),(0x69a94f4ca39ebaacc2e4,51,51),(0xfcfa22f3084bae3814f8,51,52),(0x943d2fb4d44da6379f0,53,53)]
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
theorem conclusion : AffineWireTree.Solves t2318 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2318

namespace W113Vega13.C08
open QuadraticCertificate FlatCases
theorem solve2318 : AffineWireTree.Solves t2318 goal := N2318.conclusion
theorem solve2317 : AffineWireTree.Solves t2317 goal := N2317.conclusion
theorem solve2316 : AffineWireTree.Solves t2316 goal := N2316.conclusion
theorem solve2315 : AffineWireTree.Solves t2315 goal := AffineWireTree.combine t2315 l2315 goal solve2316 solve2317
theorem solve2314 : AffineWireTree.Solves t2314 goal := N2314.conclusion
theorem solve2313 : AffineWireTree.Solves t2313 goal := N2313.conclusion
theorem solve2312 : AffineWireTree.Solves t2312 goal := N2312.conclusion
theorem solve2311 : AffineWireTree.Solves t2311 goal := N2311.conclusion
theorem solve2310 : AffineWireTree.Solves t2310 goal := AffineWireTree.combine t2310 l2310 goal solve2311 solve2312
theorem solve2309 : AffineWireTree.Solves t2309 goal := AffineWireTree.combine t2309 l2309 goal solve2310 solve2313
theorem solve2308 : AffineWireTree.Solves t2308 goal := AffineWireTree.combine t2308 l2308 goal solve2309 solve2314
theorem solve2307 : AffineWireTree.Solves t2307 goal := AffineWireTree.combine t2307 l2307 goal solve2308 solve2315
theorem solve2306 : AffineWireTree.Solves t2306 goal := N2306.conclusion
theorem solve2305 : AffineWireTree.Solves t2305 goal := AffineWireTree.combine t2305 l2305 goal solve2306 solve2307
theorem solve2304 : AffineWireTree.Solves t2304 goal := AffineWireTree.combine t2304 l2304 goal solve2305 solve2318
theorem solve2303 : AffineWireTree.Solves t2303 goal := N2303.conclusion
theorem solve2302 : AffineWireTree.Solves t2302 goal := N2302.conclusion
theorem solve2301 : AffineWireTree.Solves t2301 goal := AffineWireTree.combine t2301 l2301 goal solve2302 solve2303
theorem solve2300 : AffineWireTree.Solves t2300 goal := N2300.conclusion
theorem solve2299 : AffineWireTree.Solves t2299 goal := AffineWireTree.combine t2299 l2299 goal solve2300 solve2301
theorem solve2298 : AffineWireTree.Solves t2298 goal := N2298.conclusion
theorem solve2297 : AffineWireTree.Solves t2297 goal := AffineWireTree.combine t2297 l2297 goal solve2298 solve2299
theorem solve2296 : AffineWireTree.Solves t2296 goal := AffineWireTree.combine t2296 l2296 goal solve2297 solve2304
theorem solve2295 : AffineWireTree.Solves t2295 goal := N2295.conclusion
theorem solve2294 : AffineWireTree.Solves t2294 goal := N2294.conclusion
theorem solve2293 : AffineWireTree.Solves t2293 goal := AffineWireTree.combine t2293 l2293 goal solve2294 solve2295
theorem solve2292 : AffineWireTree.Solves t2292 goal := N2292.conclusion
theorem solve2291 : AffineWireTree.Solves t2291 goal := N2291.conclusion
theorem solve2290 : AffineWireTree.Solves t2290 goal := N2290.conclusion
theorem solve2289 : AffineWireTree.Solves t2289 goal := AffineWireTree.combine t2289 l2289 goal solve2290 solve2291
theorem solve2288 : AffineWireTree.Solves t2288 goal := AffineWireTree.combine t2288 l2288 goal solve2289 solve2292
theorem solve2287 : AffineWireTree.Solves t2287 goal := AffineWireTree.combine t2287 l2287 goal solve2288 solve2293
theorem solve2286 : AffineWireTree.Solves t2286 goal := N2286.conclusion
theorem solve2285 : AffineWireTree.Solves t2285 goal := N2285.conclusion
theorem solve2284 : AffineWireTree.Solves t2284 goal := N2284.conclusion
theorem solve2283 : AffineWireTree.Solves t2283 goal := N2283.conclusion
theorem solve2282 : AffineWireTree.Solves t2282 goal := N2282.conclusion
theorem solve2281 : AffineWireTree.Solves t2281 goal := AffineWireTree.combine t2281 l2281 goal solve2282 solve2283
theorem solve2280 : AffineWireTree.Solves t2280 goal := N2280.conclusion
theorem solve2279 : AffineWireTree.Solves t2279 goal := AffineWireTree.combine t2279 l2279 goal solve2280 solve2281
theorem solve2278 : AffineWireTree.Solves t2278 goal := AffineWireTree.combine t2278 l2278 goal solve2279 solve2284
theorem solve2277 : AffineWireTree.Solves t2277 goal := AffineWireTree.combine t2277 l2277 goal solve2278 solve2285
theorem solve2276 : AffineWireTree.Solves t2276 goal := N2276.conclusion
theorem solve2275 : AffineWireTree.Solves t2275 goal := AffineWireTree.combine t2275 l2275 goal solve2276 solve2277
theorem solve2274 : AffineWireTree.Solves t2274 goal := N2274.conclusion
theorem solve2273 : AffineWireTree.Solves t2273 goal := AffineWireTree.combine t2273 l2273 goal solve2274 solve2275
theorem solve2272 : AffineWireTree.Solves t2272 goal := N2272.conclusion
theorem solve2271 : AffineWireTree.Solves t2271 goal := N2271.conclusion
theorem solve2270 : AffineWireTree.Solves t2270 goal := AffineWireTree.combine t2270 l2270 goal solve2271 solve2272
theorem solve2269 : AffineWireTree.Solves t2269 goal := N2269.conclusion
theorem solve2268 : AffineWireTree.Solves t2268 goal := AffineWireTree.combine t2268 l2268 goal solve2269 solve2270
theorem solve2267 : AffineWireTree.Solves t2267 goal := N2267.conclusion
theorem solve2266 : AffineWireTree.Solves t2266 goal := AffineWireTree.combine t2266 l2266 goal solve2267 solve2268
theorem solve2265 : AffineWireTree.Solves t2265 goal := N2265.conclusion
theorem solve2264 : AffineWireTree.Solves t2264 goal := N2264.conclusion
theorem solve2263 : AffineWireTree.Solves t2263 goal := AffineWireTree.combine t2263 l2263 goal solve2264 solve2265
theorem solve2262 : AffineWireTree.Solves t2262 goal := N2262.conclusion
theorem solve2261 : AffineWireTree.Solves t2261 goal := AffineWireTree.combine t2261 l2261 goal solve2262 solve2263
theorem solve2260 : AffineWireTree.Solves t2260 goal := N2260.conclusion
theorem solve2259 : AffineWireTree.Solves t2259 goal := N2259.conclusion
theorem solve2258 : AffineWireTree.Solves t2258 goal := AffineWireTree.combine t2258 l2258 goal solve2259 solve2260
theorem solve2257 : AffineWireTree.Solves t2257 goal := AffineWireTree.combine t2257 l2257 goal solve2258 solve2261
theorem solve2256 : AffineWireTree.Solves t2256 goal := AffineWireTree.combine t2256 l2256 goal solve2257 solve2266
theorem solve2255 : AffineWireTree.Solves t2255 goal := AffineWireTree.combine t2255 l2255 goal solve2256 solve2273
theorem solve2254 : AffineWireTree.Solves t2254 goal := AffineWireTree.combine t2254 l2254 goal solve2255 solve2286
theorem solve2253 : AffineWireTree.Solves t2253 goal := N2253.conclusion
theorem solve2252 : AffineWireTree.Solves t2252 goal := AffineWireTree.combine t2252 l2252 goal solve2253 solve2254
theorem solve2251 : AffineWireTree.Solves t2251 goal := AffineWireTree.combine t2251 l2251 goal solve2252 solve2287
theorem solve2250 : AffineWireTree.Solves t2250 goal := N2250.conclusion
theorem solve2249 : AffineWireTree.Solves t2249 goal := AffineWireTree.combine t2249 l2249 goal solve2250 solve2251
theorem solve2248 : AffineWireTree.Solves t2248 goal := N2248.conclusion
theorem solve2247 : AffineWireTree.Solves t2247 goal := N2247.conclusion
theorem solve2246 : AffineWireTree.Solves t2246 goal := N2246.conclusion
theorem solve2245 : AffineWireTree.Solves t2245 goal := AffineWireTree.combine t2245 l2245 goal solve2246 solve2247
theorem solve2244 : AffineWireTree.Solves t2244 goal := N2244.conclusion
theorem solve2243 : AffineWireTree.Solves t2243 goal := AffineWireTree.combine t2243 l2243 goal solve2244 solve2245
theorem solve2242 : AffineWireTree.Solves t2242 goal := N2242.conclusion
theorem solve2241 : AffineWireTree.Solves t2241 goal := AffineWireTree.combine t2241 l2241 goal solve2242 solve2243
theorem solve2240 : AffineWireTree.Solves t2240 goal := AffineWireTree.combine t2240 l2240 goal solve2241 solve2248
theorem solve2239 : AffineWireTree.Solves t2239 goal := AffineWireTree.combine t2239 l2239 goal solve2240 solve2249
theorem solve2238 : AffineWireTree.Solves t2238 goal := AffineWireTree.combine t2238 l2238 goal solve2239 solve2296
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

theorem solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H3_R1_H3_R1.H1 := by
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
    have v2140 : Valid t2140 x := by
      refine push_valid 38 t2139 ⟨l2139, false⟩ x v2139 ?_
      change 0 ≤ evalLinear l2139 x
      rw [e2139]
      exact hpos 4412 (by decide)
    have e2140 : evalLinear l2140 x = signedMass w 5263 := eval_mask w 5263 l2140 (by decide +kernel)
    have v2232 : Valid t2232 x := by
      refine push_valid 38 t2140 ⟨negLinear l2140, true⟩ x v2140 ?_
      change 0 < evalLinear (negLinear l2140) x
      rw [evalLinear_neg, e2140]
      exact neg_pos.mpr (hneg 5263 (by decide))
    have e2232 : evalLinear l2232 x = signedMass w 2643 := eval_mask w 2643 l2232 (by decide +kernel)
    have v2236 : Valid t2236 x := by
      refine push_valid 38 t2232 ⟨negLinear l2232, true⟩ x v2232 ?_
      change 0 < evalLinear (negLinear l2232) x
      rw [evalLinear_neg, e2232]
      exact neg_pos.mpr (hneg 2643 (by decide))
    have e2236 : evalLinear l2236 x = signedMass w 3271 := eval_mask w 3271 l2236 (by decide +kernel)
    have v2237 : Valid t2237 x := by
      refine push_valid 38 t2236 ⟨l2236, false⟩ x v2236 ?_
      change 0 ≤ evalLinear l2236 x
      rw [e2236]
      exact hpos 3271 (by decide)
    have e2237 : evalLinear l2237 x = signedMass w 7303 := eval_mask w 7303 l2237 (by decide +kernel)
    have v2238 : Valid t2238 x := by
      refine push_valid 38 t2237 ⟨l2237, false⟩ x v2237 ?_
      change 0 ≤ evalLinear l2237 x
      rw [e2237]
      exact hpos 7303 (by decide)
    exact solve2238 x (fun j => hw.nonneg _) (weights_mass w hw) v2238
  obtain ⟨s, h0, hm, he⟩ := hs
  refine ⟨s, h0, hm, ?_⟩
  rw [quadratic_eq_classical] at he
  exact he
end W113Vega13.PhysicalCase

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H3_R1_H3_R1.H1 := W113Vega13.PhysicalCase.solution
