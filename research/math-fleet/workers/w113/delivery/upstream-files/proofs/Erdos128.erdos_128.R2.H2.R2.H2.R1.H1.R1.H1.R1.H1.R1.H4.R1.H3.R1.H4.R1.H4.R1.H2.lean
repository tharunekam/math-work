import OMAReductions.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H4_R1_H4_R1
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
def t10833 := AffineClosure.negative t8833 l8833
def l10833 : Linear 13 := ![1,1,1,-1,-1,-1,1,1,-1,-1,1,1,-1]
def t11409 := AffineClosure.negative t10833 l10833
def l11409 : Linear 13 := ![1,-1,-1,1,1,1,-1,1,-1,1,-1,1,1]
def t11551 := AffineClosure.negative t11409 l11409
def l11551 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,-1,1]
def t11569 := AffineClosure.negative t11551 l11551
def l11569 : Linear 13 := ![1,-1,1,1,1,1,-1,-1,1,-1,-1,-1,1]
def t11639 := AffineClosure.negative t11569 l11569
def l11639 : Linear 13 := ![1,1,1,1,-1,-1,1,1,-1,-1,1,-1,-1]
def t11640 := AffineClosure.positive t11639 l11639
def l11640 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,1,1]
def t11641 := AffineClosure.positive t11640 l11640
def t11642 := AffineClosure.negative t11640 l11640
def l11642 : Linear 13 := ![-1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,1]
def t11643 := AffineClosure.positive t11642 l11642
def l11643 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t11644 := AffineClosure.positive t11643 l11643
def t11645 := AffineClosure.negative t11643 l11643
def t11646 := AffineClosure.negative t11642 l11642
def t11647 := AffineClosure.negative t11639 l11639
def l11647 : Linear 13 := ![1,1,1,1,-1,-1,1,1,-1,-1,1,1,-1]
def t11648 := AffineClosure.positive t11647 l11647
def l11648 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,1]
def t11649 := AffineClosure.positive t11648 l11648
def l11649 : Linear 13 := ![1,1,1,-1,1,-1,1,1,-1,-1,1,1,-1]
def t11650 := AffineClosure.positive t11649 l11649
def t11651 := AffineClosure.negative t11649 l11649
def l11651 : Linear 13 := ![1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t11652 := AffineClosure.positive t11651 l11651
def t11653 := AffineClosure.negative t11651 l11651
def t11654 := AffineClosure.negative t11648 l11648
def l11654 : Linear 13 := ![-1,1,-1,-1,1,-1,1,1,-1,1,-1,-1,1]
def t11655 := AffineClosure.positive t11654 l11654
def t11656 := AffineClosure.negative t11654 l11654
def l11656 : Linear 13 := ![1,1,1,-1,-1,-1,1,1,-1,-1,1,1,1]
def t11657 := AffineClosure.positive t11656 l11656
def l11657 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t11658 := AffineClosure.positive t11657 l11657
def t11659 := AffineClosure.negative t11657 l11657
def t11660 := AffineClosure.negative t11656 l11656
def t11661 := AffineClosure.negative t11647 l11647
def l11661 : Linear 13 := ![1,1,-1,-1,-1,-1,1,-1,-1,1,1,1,-1]
def t11662 := AffineClosure.positive t11661 l11661
def l11662 : Linear 13 := ![1,1,1,-1,1,-1,1,1,-1,-1,1,1,-1]
def t11663 := AffineClosure.positive t11662 l11662
def t11664 := AffineClosure.negative t11662 l11662
def l11664 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,1,1]
def t11665 := AffineClosure.positive t11664 l11664
def l11665 : Linear 13 := ![1,1,-1,-1,-1,-1,1,1,1,1,-1,-1,-1]
def t11666 := AffineClosure.positive t11665 l11665
def l11666 : Linear 13 := ![-1,-1,1,1,1,-1,1,-1,1,-1,1,1,-1]
def t11667 := AffineClosure.positive t11666 l11666
def t11668 := AffineClosure.negative t11666 l11666
def t11669 := AffineClosure.negative t11665 l11665
def t11670 := AffineClosure.negative t11664 l11664
def l11670 : Linear 13 := ![1,1,1,-1,-1,-1,1,1,-1,-1,1,1,1]
def t11671 := AffineClosure.positive t11670 l11670
def t11672 := AffineClosure.negative t11670 l11670
def l11672 : Linear 13 := ![1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t11673 := AffineClosure.positive t11672 l11672
def l11673 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,1,-1,-1,1,1]
def t11674 := AffineClosure.positive t11673 l11673
def t11675 := AffineClosure.negative t11673 l11673
def l11675 : Linear 13 := ![1,1,1,1,-1,-1,1,1,-1,-1,1,1,1]
def t11676 := AffineClosure.positive t11675 l11675
def l11676 : Linear 13 := ![1,1,1,1,-1,-1,1,-1,-1,-1,1,1,1]
def t11677 := AffineClosure.positive t11676 l11676
def l11677 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,1]
def t11678 := AffineClosure.positive t11677 l11677
def t11679 := AffineClosure.negative t11677 l11677
def l11679 : Linear 13 := ![1,1,-1,-1,1,-1,1,1,-1,1,-1,-1,1]
def t11680 := AffineClosure.positive t11679 l11679
def t11681 := AffineClosure.negative t11679 l11679
def t11682 := AffineClosure.negative t11676 l11676
def t11683 := AffineClosure.negative t11675 l11675
def t11684 := AffineClosure.negative t11672 l11672
def l11684 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,1,-1,-1,1,1]
def t11685 := AffineClosure.positive t11684 l11684
def l11685 : Linear 13 := ![1,1,-1,1,-1,-1,1,1,-1,1,-1,-1,1]
def t11686 := AffineClosure.positive t11685 l11685
def l11686 : Linear 13 := ![-1,1,-1,-1,-1,-1,1,-1,-1,1,1,1,-1]
def t11687 := AffineClosure.positive t11686 l11686
def l11687 : Linear 13 := ![1,1,-1,-1,1,-1,1,1,-1,1,-1,1,1]
def t11688 := AffineClosure.positive t11687 l11687
def t11689 := AffineClosure.negative t11687 l11687
def t11690 := AffineClosure.negative t11686 l11686
def t11691 := AffineClosure.negative t11685 l11685
def t11692 := AffineClosure.negative t11684 l11684
def l11692 : Linear 13 := ![1,-1,1,1,1,1,-1,1,-1,1,-1,1,1]
def t11693 := AffineClosure.positive t11692 l11692
def l11693 : Linear 13 := ![1,-1,1,1,1,1,1,-1,1,-1,-1,1,-1]
def t11694 := AffineClosure.positive t11693 l11693
def l11694 : Linear 13 := ![-1,-1,1,1,1,1,1,1,1,-1,-1,1,-1]
def t11695 := AffineClosure.positive t11694 l11694
def t11696 := AffineClosure.negative t11694 l11694
def l11696 : Linear 13 := ![1,1,1,1,-1,-1,1,1,-1,-1,1,1,1]
def t11697 := AffineClosure.positive t11696 l11696
def t11698 := AffineClosure.negative t11696 l11696
def t11699 := AffineClosure.negative t11693 l11693
def l11699 : Linear 13 := ![1,1,-1,1,-1,-1,1,1,-1,1,-1,-1,1]
def t11700 := AffineClosure.positive t11699 l11699
def l11700 : Linear 13 := ![1,1,-1,-1,1,-1,1,1,-1,1,-1,-1,1]
def t11701 := AffineClosure.positive t11700 l11700
def t11702 := AffineClosure.negative t11700 l11700
def t11703 := AffineClosure.negative t11699 l11699
def t11704 := AffineClosure.negative t11692 l11692
def l11704 : Linear 13 := ![1,1,1,1,-1,-1,1,1,-1,-1,1,1,1]
def t11705 := AffineClosure.positive t11704 l11704
def l11705 : Linear 13 := ![-1,1,-1,1,1,-1,1,1,-1,1,-1,-1,1]
def t11706 := AffineClosure.positive t11705 l11705
def l11706 : Linear 13 := ![1,1,-1,-1,1,-1,1,1,-1,1,-1,-1,1]
def t11707 := AffineClosure.positive t11706 l11706
def t11708 := AffineClosure.negative t11706 l11706
def t11709 := AffineClosure.negative t11705 l11705
def t11710 := AffineClosure.negative t11704 l11704
def t11711 := AffineClosure.negative t11661 l11661
def l11711 : Linear 13 := ![1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t11712 := AffineClosure.positive t11711 l11711
def t11713 := AffineClosure.negative t11711 l11711
end W113Vega13.C00

namespace W113Vega13.C00.N11641
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11641
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11641.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x1f15bdf278884fe0,0x112011000111,[.raw 2 0x35f5fd5 8 0x130020204012e02]⟩,⟨2,0x417f59fae1cb16c4,0x110201000111,[.raw 2 0x35fdfd5 10 0x12d020004012e020704]⟩,⟨2,0x618ea7b49b092f80,0x110201000110,[.raw 2 0x35fdfd7 10 0x12d02012e0207020006]⟩,⟨2,0x8fd159122b1e5dd0,0x1002100111100,[.raw 2 0x1fdf55f 8 0x12e020204013002]⟩,⟨2,0x21cc399436d121f8,0x2100100111100,[.raw 2 0x37df55f 6 0x13302012b02]⟩,⟨2,0x16506b9dfafbc238,0x1001210111000,[.raw 2 0x1f7757f 10 0x12e020704012d020004]⟩,⟨2,0x31d716d71d628eec,0x1001210111001,[.raw 2 0x1f7757d 10 0x12e0207020006012d02]⟩,⟨2,0x2b45882e29b5620e,0x211011000011,[.raw 2 0x3d75ff5 6 0x13002013302]⟩,⟨2,0x379143c843a22012,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11641.length) := [(0x2a9a153ddc563760,0,29),(0x86db13d36c93ee40,0,34),(0xa5d3476dbc84054,0,40),(0xf2417298c89e5590,0,44),(0x1ec3c87d7de104524,1,47),(0xb394f3a180a3d8cf0,2,34),(0xe1dcfad7399241c0,4,18),(0x2d59cf5b5a7fde9f0,4,36),(0x323b8bf80ef4009c,4,40),(0x14d91bdcd68474e3c,4,44),(0x7142a6c2ed9e7a34c,4,48),(0x118d9b2edd5ed6d0,13,13),(0xf53e440bd9a2e50,13,25),(0x324d1386b246272b0,13,35),(0x3e1d54d87a684cc0,13,36),(0x11c7e16c766791474,13,44),(0x10abcb99709f4930,13,49),(0x17321f1be543c02e,13,51),(0x6b6d777b04b13878,14,35),(0x4659fcf2db86e6b8,14,36),(0x6df8856aa2912370,14,46),(0x13a855d18853b3b0,14,49),(0xc7cd6909332d89b8,15,34),(0x1f458639dfd8ac58,15,44),(0x11ccb4040bf6c8bc,16,50),(0x698a1768a33dd148,17,46),(0x50e044731852e51c,17,51),(0x240ce83d51e66ae8,18,25),(0x9ba949c671d12e70,19,35),(0x12885c0fdcbdc3b18,22,50),(0xadcc05f72863dc70,23,46),(0x5a190a11cc29e830,24,24),(0xcfec01364fbba560,24,34),(0xbb68e1cd8dcede28,24,36),(0x63ba3474fbfddf3c,24,44),(0x2c411fc056bed310,24,46),(0x52e05eeb228ae004,25,29),(0x1eec958b1a7aa620,25,32),(0x1fc057fabc242834,25,33),(0x1f6e3912714b47730,25,35),(0x124adc6563a22b418,25,44),(0x86b0663eb6506364,25,46),(0x405eee5e665d29b8,25,47),(0x17512452af352436,25,50),(0xb43727e0fe71618,26,36),(0xd343e38745dd549c,26,47),(0x459b66389059f898,26,49),(0x1ded4d800e7db22b4,26,51),(0xcad8561d90dc5c60,27,34),(0x36353473b6ee7608,28,50),(0xdea4b0e1b90d708,29,29),(0xcfd6a5387a607b20,29,36),(0xff8bf2d4b3d6da60,29,48),(0x62d18450b23a7d78,30,35),(0x1374be1d3db721158,32,35),(0x3e07c0e7748d2f748,32,36),(0x94b0bcda3625d6f0,32,44),(0x1d4ad419c7940a4a4,32,46),(0x483820994ac50c40,32,49),(0x483f19e8f8321490,33,33),(0x1ad31262f71191328,33,35),(0x1bf1496c832ccd04c,33,47),(0x7aaf4d13e4ac6470,33,49),(0x294d6e9d0485c3a1c,33,51),(0x2c9ccc5f087802c40,34,34),(0x2f62bac186f82e1c,35,39),(0x376f2d71924fc6954,35,45),(0x69e475839df0d1d,39,51),(0x4f2a74974e06c8,40,40),(0x107a994a58e6e2f4,40,50),(0xdb3b95e631c016c,41,50),(0x5a7426adff7cf27a,44,47),(0x19e4c55634118f8ea,44,50),(0x34d532833412df7b3,44,51),(0x298d903519f14e46c,45,51),(0x9b38d54bcfd20338,46,47),(0x119655a4bfde97f5a,47,47),(0x2e6a4e303bb1ad56c,47,49),(0xaa78652e7163f1fa,47,50),(0x3c93531a9e9f421f,47,51),(0xf97b9623b870a28c,49,49),(0x1297a26b3f413e6ec,49,51),(0x7ad9d12bf014c615,51,51)]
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
theorem conclusion : AffineWireTree.Solves t11641 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11641

namespace W113Vega13.C00.N11644
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11644
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11644.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x1f64f4394ff60,0x112011000111,[.raw 2 0x35f5fd5 8 0x130020204012e02]⟩,⟨2,0x19e75e453ead0,0x12011000111,[.raw 2 0x3df5fd5 10 0x133020204012e020b04]⟩,⟨2,0x2a25b2086a8b0,0x1001010111201,[.raw 2 0x1f7757d 8 0x135020004012d02]⟩,⟨2,0x281a858b30910,0x110201000111,[.raw 2 0x35fdfd5 10 0x12d020004012e020704]⟩,⟨2,0x2ad59114ca4a0,0x110201000110,[.raw 2 0x35fdfd7 10 0x12d02012e0207020006]⟩,⟨2,0x63a98a3fb2c00,0x1001010111200,[.raw 2 0x1f7757f 8 0x13502012d020004]⟩,⟨2,0x5e62c9839e50,0x10201000110,[.raw 2 0x3dfdfd7 12 0x12f02012e020b0207020008]⟩,⟨2,0x3f8d6d1157ab0,0x110101000210,[.raw 2 0x35ddff7 8 0x12d020135020004]⟩,⟨2,0xb04f4ab73b120,0x1001210111000,[.raw 2 0x1f7757f 10 0x12e020704012d020004]⟩,⟨2,0x4ab70691559e0,0x110101000211,[.raw 2 0x35ddff5 8 0x12d020004013502]⟩,⟨2,0x566666fcec470,0x12011000011,[.raw 2 0x3df5ff5 10 0x13302012e020b020206]⟩,⟨2,0x8ac3a08711210,0x110011002111,[.raw 2 0x35f5fd5 8 0x132020b04012e02]⟩,⟨2,0x6756d08c6abd0,0x11021000011,[.raw 2 0x3d7dff5 10 0x1330201350224020b06]⟩,⟨2,0x3988f24692410,0x111021000011,[.raw 2 0x357dff5 8 0x130020135022404]⟩,⟨2,0x908d2650ff340,0x1000120111100,[.raw 2 0x1fdf55f 8 0x135022404013002]⟩,⟨2,0x2ea66be3e1430,0x1100120111100,[.raw 2 0x17df55f 10 0x1350224020b06013302]⟩,⟨2,0x5d3bb26a88860,0x1002100111100,[.raw 2 0x1fdf55f 8 0x12e020204013002]⟩,⟨2,0x6056075a1bc0,0x1101010111201,[.raw 2 0x177757d 10 0x135020b020006012f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11644.length) := [(0x15f1f71289a1a0,0,49),(0x9cc209c2112b20,0,51),(0x16f589704109a0,3,32),(0x1a3d3eff189b20,7,44),(0x595737cf3a220,11,15),(0x57fc5b60d4d40,11,16),(0x172d182aaa7ea0,11,17),(0x78fad887fb0620,11,26),(0x1700f18e5ce350,11,47),(0x422dd6196f7c0,11,52),(0xcff67995122c0,12,13),(0x593e09677d8040,12,33),(0x605c3973ca180,13,13),(0x20b3163eae800,13,18),(0x2400127dc500,13,33),(0x8df0badfa49fc0,13,35),(0x14b0ba1b0d44a0,13,44),(0x2d2a8284dde790,13,46),(0x295f6a4532d678,14,35),(0x1566e8866aee20,14,44),(0xf0d75c763d630,14,49),(0x263b232fe21540,15,36),(0x92187e8a967e0,16,50),(0x1382777b97220,18,18),(0x49781e3403520,18,25),(0x85604d1c36f20,18,49),(0x8b06bc74f3c10,19,35),(0x33f3b1b8d43f0a,21,35),(0x17833d49f59030,22,35),(0x6b7a2b8a0c4a40,22,36),(0x85455d3692060,24,24),(0x558e44194815c0,24,34),(0xbd90358333e80,24,36),(0xca71c324c5a70,24,52),(0x1dc8e9a662360,25,32),(0xde64ae73ee60,25,33),(0x1186d47956a370,25,44),(0x242b18d49006a0,25,46),(0x1d19b75267b5c0,25,47),(0xcd18708f7be90,26,53),(0x458745f0b9430,28,35),(0x32a65ad9771d40,28,36),(0xd6706a32d460,29,50),(0x365654890464f0,30,35),(0xd29ee300325fa,31,35),(0xc859e41877aa0,31,52),(0xfd9a7b9c400,32,36),(0xab37443357710,32,44),(0x39ce3618840fc0,32,46),(0xd916cf9d083a0,33,33),(0x908296d8728350,33,35),(0x5fa1989de98680,33,36),(0x1dfcc2db010d20,34,34),(0x67a21bc1fb7b10,34,53),(0x3fb31ae2c79c38,35,35),(0x3eceee72e767b,35,42),(0x3de74651541958,35,48),(0x2fd84878214fb7,35,50),(0x3801046b86e40,36,38),(0x60c7e3e9b17f60,36,44),(0x4c3fc6c8a98,40,40),(0x12b81a26ba850,40,49),(0x43717560cff0,41,50),(0x2bc137bc0ab078,44,50),(0x598a4791415a70,44,53),(0x4f0373d1a55c48,45,45),(0x145c99b63c9e50,45,53),(0xcd4abd4753008,46,50),(0xa6bcb800e95888,46,53),(0x267f1d50eaeff8,47,49),(0x29e21bac125678,47,50),(0xa86bba09c7290,49,50),(0xf860593fa4a00,51,51),(0x5324f0be6e3508,52,53)]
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
theorem conclusion : AffineWireTree.Solves t11644 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11644

namespace W113Vega13.C00.N11645
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11645
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11645.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x27a5f,0x12011000011,[.raw 2 0x3df5ff5 10 0x13302012e020b020206]⟩,⟨2,0x388a1,0x112011000011,[.raw 2 0x35f5ff5 8 0x13002012e020204]⟩,⟨2,94182,0x112011000111,[.raw 2 0x35f5fd5 8 0x130020204012e02]⟩,⟨2,66864,0x12011000111,[.raw 2 0x3df5fd5 10 0x133020204012e020b04]⟩,⟨2,85352,0x110201000110,[.raw 2 0x35fdfd7 10 0x12d02012e0207020006]⟩,⟨2,11907,0x110201000111,[.raw 2 0x35fdfd5 10 0x135020204012e020704]⟩,⟨2,0x30d2a,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013502]⟩,⟨2,93813,0x110201000011,[.raw 2 0x35fdff5 22 0x13502012a01290128012701261421141a461801af11]⟩,⟨2,53921,0x1002100111100,[.raw 2 0x1fdf55f 8 0x12e020204013002]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11645.length) := [(31002,0,0),(62491,0,1),(62169,0,2),(62926,0,3),(62676,0,4),(62076,0,5),(62971,0,6),(61537,0,7),(62073,0,8),(62163,0,9),(61845,0,10),(0x115039,0,11),(62652,0,12),(0x9a55c,0,13),(0x18f34f,0,25),(0x4d6d2e,0,36),(0xc0fb6,0,44),(0x1f5b76,0,49),(0x3899a7,0,50),(0x129b26,0,53),(30821,1,1),(61891,1,2),(61484,1,3),(62300,1,4),(62366,1,5),(61290,1,6),(63294,1,7),(62367,1,8),(62333,1,9),(63283,1,10),(62261,1,11),(61313,1,12),(30924,2,2),(62017,2,3),(62672,2,4),(62175,2,5),(61943,2,6),(62723,2,7),(62186,2,8),(62254,2,9),(63050,2,10),(62286,2,11),(61665,2,12),(0x3a459e,2,36),(31025,3,3),(61994,3,4),(62560,3,5),(61520,3,6),(63096,3,7),(62558,3,8),(62354,3,9),(62515,3,10),(62239,3,11),(61968,3,12),(30674,4,4),(62508,4,5),(61883,4,6),(62432,4,7),(62505,4,8),(62303,4,9),(61714,4,10),(0x258d03,4,11),(0x1678f8,4,12),(0x1b662,4,14),(23003,4,18),(0x1cda27,4,49),(0x286a19,4,50),(0x15017c,4,53),(31078,5,5),(62605,5,6),(61937,5,7),(62155,5,8),(62230,5,9),(62099,5,10),(62239,5,11),(62428,5,12),(30487,6,6),(63580,6,7),(62601,6,8),(62378,6,9),(63069,6,10),(62236,6,11),(61407,6,12),(30357,7,7),(61903,7,8),(62098,7,9),(61127,7,10),(62214,7,11),(63305,7,12),(0x1ed274,7,44),(0x4977a7,7,52),(31087,8,8),(62196,8,9),(62100,8,10),(62244,8,11),(62390,8,12),(31120,9,9),(62100,9,10),(62213,9,11),(62361,9,12),(30573,10,10),(62241,10,11),(63178,10,12),(31124,11,11),(0x37c6f1,11,12),(0x70593,11,26),(0xd6c8d,11,33),(0x3d13a0,11,34),(0x233b2b,11,35),(0x1ea694,11,36),(0x2cd05,11,46),(0x1fa232,11,53),(30698,12,12),(67411,12,13),(0x7826a,12,32),(0x18c9f,13,13),(13454,13,35),(2915,13,40),(0x326d9,13,46),(46006,13,52),(0xd80ff,13,53),(0x1cd94,14,26),(0x173e62,14,35),(0x5e3b9,14,52),(0x89ab5,15,35),(0x8cf52,15,50),(0x9efc1,24,36),(0x312b9,25,32),(99548,25,33),(0x79ee5,25,34),(0xaefe6,25,35),(0x197d2f,25,46),(0x5e469,25,52),(0x41940,25,53),(0x30bf0,26,35),(0xcd1f4,26,36),(0x518ed,28,36),(0x1cd39,30,35),(0x7df65,32,35),(0xeed0f,32,36),(0x35858,32,44),(0x4340b,32,46),(43093,32,50),(0xaa902,32,53),(0xd9240,33,35),(0x3e0a2,33,50),(33529,33,53),(0x2f3995,34,36),(62237,35,41),(0x8b115,35,45),(0x3be463,35,48),(0x3dc2fe,35,50),(0x15c6af,36,44),(0xbe39a,36,52),(0x3a72b,44,50),(0x3358f,44,51),(0x19d340,45,53),(0x18f8b,46,49),(0x15d2f4,46,50),(0x9dbbc,47,50),(0x42d9f,48,53),(72077,49,52),(0x137da1,50,52),(0x26b489,50,53),(28357,52,52),(0x129a24,53,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1238,![17,-29,-14,-20,-1,8,-35,40,8,4,31,0,-29]),(514,![17,5,21,-14,-40,10,-14,7,10,2,-22,0,15]),(1048,![37,-34,-17,40,9,8,8,6,8,5,-20,0,20])]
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
theorem conclusion : AffineWireTree.Solves t11645 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11645

namespace W113Vega13.C00.N11646
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11646
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11646.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x15d1200a,0x12011000011,[.raw 2 0x3df5ff5 10 0x13302012e020b020206]⟩,⟨2,0xb1f9eac,0x110101000120,[.raw 2 0x35ddfdf 29 0x12d0219341431142e192c142414220221161a08190210020f040d4619]⟩,⟨2,0xdc7414a,0x1001210111000,[.raw 2 0x1f7757f 38 0x2933402ac3102ac2e02932c0429012802de2432223c1902a218320f0a0d06eb19012d020004]⟩,⟨2,0x45fd93e,0x112011000011,[.raw 2 0x35f5ff5 8 0x13002012e020204]⟩,⟨2,0x611753,0x110201000111,[.raw 2 0x35fdfd5 38 0x12d02000402933402ac3102ac2e02932c0429012802de2432223c1902a218320f0a0d06eb19]⟩,⟨2,0x362413,0x1002100111100,[.raw 2 0x1fdf55f 8 0x12e020204013002]⟩,⟨2,0x3cb855b,0x1102100111100,[.raw 2 0x17df55f 10 0x12e020b020206013302]⟩,⟨2,0x4203001,0x1001010111021,[.raw 2 0x1f7757d 29 0x19341431142e192c142414220221161a08190210020f040d4619012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11646.length) := [(0x59cbc,0,0),(0xb434b,0,1),(0xb4ce7,0,2),(0xb3f21,0,3),(0x7618cfd0,0,4),(0xb49df,0,5),(0xb3b3f,0,6),(0xb4041,0,7),(0xb49e2,0,8),(0xb3d43,0,9),(0xb4063,0,10),(0xb3f90,0,11),(0xb401e,0,12),(0x154439e7,0,13),(0x1a5429cc,0,25),(0x75d3defb,0,47),(0x5a055,1,1),(0xb3f9f,1,2),(0xb431d,1,3),(0xb430f,1,4),(0xb4290,1,5),(0xb3ef6,1,6),(0xb4694,1,7),(0xb42af,1,8),(0xb456e,1,9),(0xb4172,1,10),(0xb4559,1,11),(0xb447d,1,12),(0x59a8d,2,2),(0xb4513,2,3),(0xb45af,2,4),(0xb3db1,2,5),(0xb45e5,2,6),(0xb4821,2,7),(0xb3dc0,2,8),(0xb47be,2,9),(0xb44aa,2,10),(0xb4465,2,11),(0xb4327,2,12),(0x1a87c3d4,2,13),(0x5a03c,3,3),(0xb41a1,3,4),(0xb44e4,3,5),(0xb4314,3,6),(0xb3f59,3,7),(0xb44c1,3,8),(0xb4020,3,9),(0xb42b9,3,10),(0xb40d6,3,11),(0xb404b,3,12),(0x59e8f,4,4),(0xb45a9,4,5),(0xb4020,4,6),(0xb42d9,4,7),(0xb4572,4,8),(0xb3e2a,4,9),(0xb4491,4,10),(0xde0858f8,4,11),(0x637df2ed,4,12),(0xc12de7d7,4,35),(0x11b06649,4,45),(0x22a4d90a,4,46),(0x59f0c,5,5),(0xb469e,5,6),(0xb43e8,5,7),(0xb3df3,5,8),(0xb45ad,5,9),(0xb42e9,5,10),(0xb42e9,5,11),(0xb4418,5,12),(0x59a3e,6,6),(0xb4ab5,6,7),(0xb46b9,6,8),(0xb46e4,6,9),(0xb3d5b,6,10),(0xb450e,6,11),(0xb490c,6,12),(0x59bcd,7,7),(0xb43f2,7,8),(0xb3ba6,7,9),(0xb44e6,7,10),(0xb417b,7,11),(0xb3c14,7,12),(0x312a9087,7,44),(0x61bc9e40,7,46),(0x59ef2,8,8),(0xb45a5,8,9),(0xb431e,8,10),(0xb4310,8,11),(0xb441a,8,12),(0x59cd4,9,9),(0xb46b9,9,10),(0xb3c92,9,11),(0xb3be2,9,12),(0x59f37,10,10),(0xb485b,10,11),(0xb472d,10,12),(0x8610b1e,10,35),(0x59eae,11,11),(0xb3d62,11,12),(0x36256c8,11,26),(0x1beaf424,11,36),(0x51712a9c,11,46),(0x3303da7e,11,52),(0x59de2,12,12),(0x2403b95f,12,24),(0x660f27b2,12,49),(0x8c3670c,12,50),(0xaa72db33,12,52),(0x4e5d426,13,29),(0xdb4ee7,13,32),(0x9a5293d,13,34),(0x60b0258a,13,35),(0x2084402a,13,44),(0x1bd8697,13,46),(0x176faca2,13,47),(0x6aacdc2,13,50),(0x175480a7,13,51),(0xabb7b3d,14,25),(0x14d6132,14,26),(0x2b9f844f,14,34),(0x404a6aee,14,36),(0x66cc245,14,46),(0x92a87e6,15,25),(0x2b404e9c,15,44),(0x18293e3,15,46),(0xca540a5,18,35),(0xe84ab30,19,35),(0x1a91712c,22,35),(0x64a7a51,23,35),(0x374db313,24,34),(0x1002bc8d,24,46),(0x30654a3,25,32),(0x2c6776cb,25,34),(0xbfeec9f,25,44),(0x4cb1711f,25,46),(0x13b45d3d,29,47),(0x13573445,30,35),(0x1e3223,32,34),(0x6637eacb,32,36),(0x77e4f27,32,46),(0x1782ee52,33,35),(0x31926bf4,33,36),(0xcc24821,33,52),(0x22e9778,34,49),(0xd8874bb7,34,50),(0x985972e7,34,52),(0x107ee31,35,39),(0x3f1969c8,35,44),(0x1b405bff,35,49),(0x4aaf1821,35,50),(0x89aa01f5,36,44),(0x207c178f,36,45),(0x34e44aaf,44,47),(0x1666e7ce,44,50),(0x5e88f0f,44,52),(0x1ca6a500,45,52),(0x15182e66,46,50),(0x1d38d30a,46,52)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0xb9942,![39,5,-27,0,22,-13,40,-20,-13,-12,16,26,-21]),(0x4fc1b,![2,11,40,4,21,-5,6,-24,-5,5,-23,12,16]),(0x67aa1,![29,-2,1,-30,1,6,-24,22,6,5,11,-2,-40]),(0xe7109,![18,2,-15,26,-24,-18,6,24,-18,-7,21,-40,5]),(0x25252,![31,-8,22,12,21,13,-2,-21,13,-3,-32,-40,0]),(0x190ff4,![19,8,-20,-13,14,-12,40,-26,-12,6,8,2,-17]),(0xb9a04,![33,-20,-34,17,29,-11,-14,25,-11,40,-24,27,27]),(0x5d9fae3,![2,1,3,4,3,-1,-1,0,-1,1,-4,2,3]),(0x27c44,![29,8,2,-18,8,8,-9,-1,8,-11,1,40,-25]),(0x5ad5377,![2,0,-2,-3,-2,0,-1,3,0,-1,4,1,-4]),(0x1f5fea,![21,8,-11,9,0,-19,40,-12,-19,-7,16,-28,-9]),(0xc0035,![26,-7,-31,13,11,-27,-9,40,-27,39,-3,19,32])]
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
theorem conclusion : AffineWireTree.Solves t11646 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11646

namespace W113Vega13.C00.N11650
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11650
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11650.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 6 → CachedRows.Data := ![⟨2,0xd765aaf,0x110201000110,[.raw 2 0x35fdfd7 10 0x12d02012e0207020006]⟩,⟨2,0xd0c5283,0x110201000111,[.raw 2 0x35fdfd5 10 0x12d020004012e020704]⟩,⟨2,0xb8fea1f,0x1002100111100,[.raw 2 0x1fdf55f 8 0x12e020204013002]⟩,⟨2,0xd9db6fe,0x112011000011,[.raw 2 0x35f5ff5 8 0x13002012e020204]⟩,⟨2,0x3def7d,0x1001210111000,[.raw 2 0x1f7757f 10 0x12e020704012d020004]⟩,⟨2,0x7ac8c34,0x1001210111001,[.raw 2 0x1f7757d 10 0x12e0207020006012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11650.length) := [(0x39324,0,0),(0x724be,0,1),(0x723c2,0,2),(0x72c24,0,3),(0x727b6,0,4),(0x7241a,0,5),(0x7287d,0,6),(0x727ff,0,7),(0x7240e,0,8),(0x72675,0,9),(0x72608,0,10),(0x724aa,0,11),(0x72764,0,12),(0x92ad2314,0,36),(0x4a3faa0,0,49),(0x39277,1,1),(0x72d4c,1,2),(0x72290,1,3),(0x725e2,1,4),(0x72851,1,5),(0x72017,1,6),(0x7263f,1,7),(0x72853,1,8),(0x724ed,1,9),(0x7257e,1,10),(0x72258,1,11),(0x723d0,1,12),(0x39333,2,2),(0x72042,2,3),(0x7242e,2,4),(0x72685,2,5),(0x72752,2,6),(0x71e5d,2,7),(0x7268a,2,8),(0x721fb,2,9),(0x72205,2,10),(0x72831,2,11),(0x728be,2,12),(0x39591,3,3),(0x7258c,3,4),(0x7260d,3,5),(0x728c8,3,6),(0x72a61,3,7),(0x72611,3,8),(0x72818,3,9),(0x72721,3,10),(0x72033,3,11),(0x72230,3,12),(0x3dda3be4,3,47),(0x8330a129,3,50),(0x39273,4,4),(0x72649,4,5),(0x7262c,4,6),(0x7261b,4,7),(0x7264e,4,8),(0x72693,4,9),(0x72593,4,10),(0x7256f,4,11),(0x7247e,4,12),(0x392b4,5,5),(0x72691,5,6),(0x723bd,5,7),(0x72568,5,8),(0x72472,5,9),(0x72456,5,10),(0x7267f,5,11),(0x7280f,5,12),(0x391a6,6,6),(0x72b20,6,7),(0x72699,6,8),(0x728b7,6,9),(0x728a3,6,10),(0x7232f,6,11),(0x7212f,6,12),(0x2e91241,6,35),(0x39364,7,7),(0x7239e,7,8),(0x72729,7,9),(0x7258b,7,10),(0x72725,7,11),(0x72805,7,12),(0x392c1,8,8),(0x7246b,8,9),(0x72458,8,10),(0x7268d,8,11),(0x727f6,8,12),(0x39374,9,9),(0x7271a,9,10),(0x72742,9,11),(0x72750,9,12),(0x393c6,10,10),(0x72a56,10,11),(0x7260a,10,12),(0x39562,11,11),(0x723fa,11,12),(0x208bfca,11,32),(0x4d917957,11,47),(0x39134,12,12),(0x1b2fdd8e,12,44),(0x94d0500,13,29),(0x5ea55bfb,13,35),(0x1b4901ec,13,36),(0xdd83eda,13,50),(0xc0e1433,14,35),(0x459e501f,14,36),(0x19cbf217,14,44),(0x4fce2f3e,14,46),(0x85ff1d3,14,53),(0x80b87b0,17,35),(0x878fd1d,17,46),(0x79882d2,18,29),(0x5f8cf6,18,33),(0x196567b6,18,53),(0x475e715,19,35),(0xada116e,21,35),(0x1c182a6,22,52),(0xdf71f1f,23,52),(0x36b3b3f7,24,46),(0xc687824,24,52),(0xdf9918,25,29),(0x37a67a,25,32),(0x5c29b8f,25,44),(0x72d3e,25,50),(0x12a1a2e9,26,32),(0xce7cf0d,26,47),(0x11e0dc72,26,52),(0x20e1b50,27,52),(0x2656af25,28,35),(0x509a94d,29,36),(0x280517b,29,53),(0xc02d9aa1,32,36),(0x4737c899,32,46),(0x1be34a55,32,49),(0x15bb69cf,32,51),(0x1db5105,32,52),(0xe2780e1,32,53),(0x3a5667c,33,33),(0x3bb69f72,33,35),(0x4e97722,33,36),(0x2e8c697,33,45),(0x2ade1c29,33,47),(0x63ea7a1,33,51),(0x39b10dd6,34,47),(0x86141ae,35,39),(0x2130a74c,35,43),(0x26ecee5e,35,49),(0x527c9d0c,35,51),(0x3cc9d326,35,53),(0x5db95578,36,44),(0xa9833cec,36,46),(0x4e1c18ed,36,47),(0x114a144e,44,50),(0x37a6ea88,44,53),(0x153a264e,46,51),(0x92aa1718,47,49),(0x52677a2d,47,51),(0x52fbe1f,47,52),(0x227ed997,47,53),(0x1ddec429,48,52),(0x7905877b,48,53),(0x3c8de9a,49,50),(0xab82463,49,52),(0x5b49323,49,53),(0x973cc766,50,51),(0x26da9a06,50,53),(0xa3047e04,51,52),(0x4d8215ef,52,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(86504,![19,-35,23,-25,-10,17,-36,27,17,17,17,-10,-40]),(0xc2eb1,![23,5,-40,-32,-16,4,21,-5,4,4,8,13,-9]),(0xf0c47,![13,9,-40,14,-1,-8,37,-34,-8,-5,8,18,13]),(0x159a52,![0,32,33,-21,-2,3,-4,-40,3,-20,-9,7,0]),(30178,![1,-28,29,-8,19,7,-12,36,7,-7,14,-40,9]),(0x14f845,![4,-22,-5,-40,-7,2,-8,15,2,14,24,36,-9]),(0xdac00,![30,-26,-35,40,2,-8,29,23,-8,14,20,-5,-19]),(0x264e2a,![7,-10,22,3,10,6,-13,27,6,-5,-11,-40,6]),(0x2104bd,![16,-11,-40,25,5,-10,14,23,-10,18,3,-8,9])]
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
theorem conclusion : AffineWireTree.Solves t11650 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11650

namespace W113Vega13.C00.N11652
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11652
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11652.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 7 → CachedRows.Data := ![⟨2,0x47c12,0x112011000011,[.raw 2 0x35f5ff5 25 0x13002053605350532052f052e02210220021a0218020e0f15]⟩,⟨2,0x1dc34,0x112011000111,[.raw 2 0x35f5fd5 8 0x130020204012e02]⟩,⟨2,37359,0x110201000110,[.raw 2 0x35fdfd7 12 0x12d0201360130012e022408]⟩,⟨2,0x1e667,0x110201000111,[.raw 2 0x35fdfd5 10 0x12d020004012e020704]⟩,⟨2,0x308b1,0x1001010111201,[.raw 2 0x1f7757d 6 0x13602012d02]⟩,⟨2,57164,0x110101000210,[.raw 2 0x35ddff7 6 0x12d02013602]⟩,⟨2,0x289a6,0x1002100111100,[.raw 2 0x1fdf55f 25 0x53605350532052f052e02210220021a0218020e0f15013002]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11652.length) := [(13129,0,0),(26869,0,1),(26298,0,2),(27203,0,3),(26673,0,4),(26271,0,5),(27449,0,6),(25900,0,7),(26286,0,8),(26225,0,9),(25943,0,10),(26942,0,11),(26906,0,12),(0xe2847,0,13),(0x1276ec,0,25),(13056,1,1),(26586,1,2),(25827,1,3),(26424,1,4),(26741,1,5),(25736,1,6),(27085,1,7),(26766,1,8),(26672,1,9),(27248,1,10),(26267,1,11),(25913,1,12),(13405,2,2),(26444,2,3),(26283,2,4),(26478,2,5),(26121,2,6),(26715,2,7),(26570,2,8),(26752,2,9),(26260,2,10),(26077,2,11),(26821,2,12),(12700,3,3),(26502,3,4),(26914,3,5),(25432,3,6),(27353,3,7),(26821,3,8),(26731,3,9),(27791,3,10),(26308,3,11),(25501,3,12),(13335,4,4),(26554,4,5),(26762,4,6),(26412,4,7),(26456,4,8),(26378,4,9),(26736,4,10),(26813,4,11),(26280,4,12),(0x16cac8,4,24),(0x804793,4,35),(0x34df18,4,51),(0x12df68,4,54),(13191,5,5),(26925,5,6),(26198,5,7),(26369,5,8),(26445,5,9),(26051,5,10),(26615,5,11),(26908,5,12),(12937,6,6),(27169,6,7),(26759,6,8),(26478,6,9),(28129,6,10),(26806,6,11),(25081,6,12),(0xff369,6,52),(12975,7,7),(26288,7,8),(26442,7,9),(25389,7,10),(26472,7,11),(27436,7,12),(0x2c37b5,7,35),(13206,8,8),(26499,8,9),(26060,8,10),(26487,8,11),(26921,8,12),(13298,9,9),(26093,9,10),(26295,9,11),(26905,9,12),(12650,10,10),(27147,10,11),(27377,10,12),(0x2f3b97,10,36),(13519,11,11),(25862,11,12),(0x464439,11,47),(0x236d3b,11,50),(12955,12,12),(0x339fb,13,13),(46064,13,29),(0x3657a,13,48),(97629,14,29),(0x214190,14,35),(0x54b77,14,36),(1160,14,44),(0x126dfe,15,35),(0x98c02,15,36),(67429,15,49),(2995,17,35),(0x19163,18,50),(0x57f54,22,36),(15920,24,35),(0x4cc71,24,44),(27375,24,46),(0x29f54,25,29),(74248,25,32),(0x3ca4c,25,33),(0x90f25,25,34),(0x17ad16,25,35),(29987,25,44),(0x13d795,25,46),(0x12b2c9,25,47),(79926,25,52),(0xdb580,25,53),(0x3bcf2,26,32),(0x2baf1,26,35),(98649,27,36),(0x32762,29,51),(0x4f1a3,31,52),(0x51fba,32,33),(0x1cc65,32,46),(0xf75da,32,47),(0x18cbc9,32,53),(0xd4871,33,36),(0x3760b,33,47),(0x6a3df,33,50),(0xb4742,33,52),(0xc93a9,34,49),(0xf7631,34,51),(0x167329,35,45),(0x259348,35,49),(0x38677d,35,50),(0x6d7cf5,35,51),(0x1395b4,35,52),(58293,36,38),(0x1706b2,36,47),(0xb169a,36,49),(0x39feb,36,51),(0x27219,36,52),(0x16d800,36,54),(49607,40,49),(0xa6cde,43,52),(0xc4ca1,44,51),(0x9de46,44,54),(0xa77b0,45,47),(0x153691,45,52),(0x24c7a7,47,49),(0x131aa4,47,51),(37733,47,52),(0x957a3,47,53),(0x4bf93,48,52),(20828,49,49),(0x3343b,49,50),(0x6231e,49,52),(0x13fafb,50,51),(0x356a5,50,53),(0x5f4ed,51,52),(0xece26,52,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(956,![21,-22,0,-35,-1,13,-36,27,11,7,40,-8,-32]),(5427,![4,4,2,-3,-1,1,-3,-4,0,1,-4,4,-2]),(4400,![19,-5,-30,2,20,0,37,-15,-8,-18,25,40,-28])]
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
theorem conclusion : AffineWireTree.Solves t11652 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11652

namespace W113Vega13.C00.N11653
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11653
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11653.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 7 → CachedRows.Data := ![⟨2,0x3d003,0x112011000111,[.raw 2 0x35f5fd5 8 0x130020204012e02]⟩,⟨2,0x3f181,0x112011000011,[.raw 2 0x35f5ff5 8 0x13002012e020204]⟩,⟨2,59650,0x110201000111,[.raw 2 0x35fdfd5 10 0x12d020004012e020704]⟩,⟨2,0x1f453,0x110201000110,[.raw 2 0x35fdfd7 10 0x12d02012e0207020006]⟩,⟨2,0x2a85b,0x1001210111100,[.raw 2 0x1f7755f 24 0x12a01290128012701261421141a461801af110136020004]⟩,⟨2,46662,0x1001010111121,[.raw 2 0x1f7755d 20 0x12a012901280127012614215a1a01af0f013602]⟩,⟨2,83142,0x1002100111100,[.raw 2 0x1fdf55f 8 0x12e020204013002]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11653.length) := [(34581,0,0),(68792,0,1),(68805,0,2),(68929,0,3),(68860,0,4),(69194,0,5),(68855,0,6),(0x6a3cda,0,7),(69199,0,8),(68924,0,9),(69344,0,10),(0x2c55fa,0,11),(68618,0,12),(42961,0,13),(0xc8673,0,14),(65926,0,15),(0xf2ad0,0,25),(20504,0,30),(0x1acf4b,0,32),(0x119f28,0,36),(16162,0,40),(0x31b8fb,0,51),(0x27a99c,0,54),(35047,1,1),(69285,1,2),(68186,1,3),(70058,1,4),(68231,1,5),(69402,1,6),(69792,1,7),(68238,1,8),(69758,1,9),(68547,1,10),(68157,1,11),(69778,1,12),(35087,2,2),(68807,2,3),(69354,2,4),(69109,2,5),(68355,2,6),(69582,2,7),(69112,2,8),(69295,2,9),(68254,2,10),(67886,2,11),(69484,2,12),(0x517ec,2,35),(0xa296d,2,36),(0x28893d,2,47),(0x63b928,2,52),(0x4fac11,2,54),(35461,3,3),(68006,3,4),(69361,3,5),(69795,3,6),(67331,3,7),(69390,3,8),(68185,3,9),(68721,3,10),(69593,3,11),(69401,3,12),(34960,4,4),(68303,4,5),(69195,4,6),(69904,4,7),(68325,4,8),(69693,4,9),(68684,4,10),(68163,4,11),(69557,4,12),(0x88c17,4,14),(0x2e945,4,18),(0xe2d61,4,23),(0x50d201,4,35),(0xcd01a,4,51),(0x271722,4,52),(0x74076,4,53),(34862,5,5),(68334,5,6),(68708,5,7),(69739,5,8),(68530,5,9),(69325,5,10),(69516,5,11),(68301,5,12),(35271,6,6),(68221,6,7),(68321,6,8),(69018,6,9),(68739,6,10),(69133,6,11),(69973,6,12),(35336,7,7),(68708,7,8),(69769,7,9),(69118,7,10),(68088,7,11),(68844,7,12),(0x11db5c,7,24),(50438,7,44),(0x46b7a5,7,47),(0x2848f2,7,52),(34865,8,8),(68544,8,9),(69312,8,10),(69503,8,11),(68311,8,12),(34770,9,9),(68837,9,10),(68405,9,11),(69317,9,12),(34988,10,10),(69936,10,11),(68042,10,12),(35340,11,11),(68002,11,12),(0x318135,11,47),(0x17ebda,11,52),(35208,12,12),(0x37df6,13,34),(0xbda61,13,48),(99573,13,50),(0x22693,13,52),(0xb09ff,14,34),(0xc8059,14,35),(0x1c1f3,14,50),(0x14a8a7,15,35),(0x5f8db,17,35),(0x221a5,18,50),(0x5518a,24,24),(0x88033,24,35),(6370,24,40),(86972,25,29),(0x19109,25,32),(0x3bd06,25,33),(0x371b3,25,34),(0x1c4eef,25,35),(0x7399d,25,44),(0xa1065,25,46),(0x82ddf,25,47),(0xb530e,25,50),(0x7a617,25,53),(0x2e16a,26,32),(23879,26,36),(0x33970,26,47),(0xbf1cd,27,35),(0x62c6e,30,35),(0x6e8a1,31,35),(0x30cd7,32,33),(0x42a55,32,50),(0x28f54,32,51),(0x13a422,32,54),(38315,33,33),(0x1145c7,33,36),(0x4db4f,34,51),(8330,35,38),(0x4c20cf,35,51),(0x366c0c,36,44),(0x649e2,36,53),(0x23aa74,44,51),(0x3e640,45,47),(0x8e795,45,52),(0xc6fc1,45,54),(0x108c6a,47,49),(0x7dd7b,47,51),(0xba240,49,52),(0x1ff7b9,50,51),(0x30724,50,54),(33993,51,52)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1362,![9,-6,3,-37,1,14,-40,32,14,5,22,6,-36]),(700,![9,35,18,-17,8,1,-18,-37,1,5,-39,40,-12]),(701,![7,-37,-19,34,-35,24,-3,-35,24,-26,18,40,-25]),(2174,![5,13,-40,-17,9,-19,26,0,-19,7,24,28,-9])]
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
theorem conclusion : AffineWireTree.Solves t11653 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11653

namespace W113Vega13.C00.N11655
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11655
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11655.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,97281,0x112011000111,[.raw 2 0x35f5fd5 8 0x130020204012e02]⟩,⟨2,0x261ba,0x110201000110,[.raw 2 0x35fdfd7 10 0x12d02012e0207020006]⟩,⟨2,58622,0x110201000111,[.raw 2 0x35fdfd5 10 0x12d020004012e020704]⟩,⟨2,10565,0x110101000120,[.raw 2 0x35ddfdf 12 0x12d02013502220203020008]⟩,⟨2,49016,0x1001210111001,[.raw 2 0x1f7757d 10 0x12e0207020006012d02]⟩,⟨2,49312,0x1002100111100,[.raw 2 0x1fdf55f 8 0x12e020204013002]⟩,⟨2,97100,0x1001010111020,[.raw 2 0x1f7757f 12 0x1350222020306012d020004]⟩,⟨2,0x23994,0x1001010111021,[.raw 2 0x1f7757d 12 0x13502220203020008012d02]⟩,⟨2,9910,0x112011000010,[.raw 2 0x35f5ff7 10 0x13102012e0202020006]⟩,⟨2,0x42e87,0x112011000011,[.raw 2 0x35f5ff5 8 0x13002012e020204]⟩,⟨2,1072,0x1001010110020,[.raw 2 0x1f775ff 12 0x135022204012d0203020006]⟩,⟨2,51166,0x1001011010020,[.raw 2 0x1f75dff 12 0x13502012d02220203020008]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11655.length) := [(8830,0,0),(17660,0,1),(17662,0,2),(17652,0,3),(17611,0,4),(17655,0,5),(17628,0,6),(17676,0,7),(17636,0,8),(17662,0,9),(17642,0,10),(17634,0,11),(17667,0,12),(0x1d7e49,0,13),(0x2794e,0,29),(0x23df4,0,32),(86394,0,40),(0x120616,0,44),(0x4004ec,0,46),(0x1ce814,0,49),(9330,1,1),(18329,1,2),(18321,1,3),(18239,1,4),(17260,1,5),(17648,1,6),(16744,1,7),(17361,1,8),(17276,1,9),(16936,1,10),(17596,1,11),(18513,1,12),(0xfaa32,1,35),(10022,2,2),(17576,2,3),(17348,2,4),(17815,2,5),(15827,2,6),(18211,2,7),(17911,2,8),(17618,2,9),(16269,2,10),(16411,2,11),(19003,2,12),(0x3f76a5,2,36),(9514,3,3),(18368,3,4),(17320,3,5),(18730,3,6),(15821,3,7),(17271,3,8),(16852,3,9),(17369,3,10),(18221,3,11),(18129,3,12),(0x6d803e,3,35),(9352,4,4),(17208,4,5),(18254,4,6),(16527,4,7),(17127,4,8),(17570,4,9),(17543,4,10),(17989,4,11),(17654,4,12),(8933,5,5),(16844,5,6),(18777,5,7),(17790,5,8),(18062,5,9),(17612,5,10),(17310,5,11),(17773,5,12),(9735,6,6),(16744,6,7),(16839,6,8),(17656,6,9),(18148,6,10),(18896,6,11),(17941,6,12),(9374,7,7),(18744,7,8),(17738,7,9),(18184,7,10),(16846,7,11),(16238,7,12),(0x37997d,7,44),(0x632f9,7,50),(8893,8,8),(18017,8,9),(17623,8,10),(17313,8,11),(17733,8,12),(8875,9,9),(17978,9,10),(17394,9,11),(16789,9,12),(9387,10,10),(18348,10,11),(16409,10,12),(9357,11,11),(17169,11,12),(9615,12,12),(0x5eaa1,12,29),(0x351d8,12,33),(0x2537d0,12,34),(0x1010a7,12,52),(87538,13,14),(0xa42fb,13,35),(2216,13,44),(18352,13,45),(0x6f18f,13,50),(0xed3b9,13,51),(61500,14,29),(0x56b67,14,34),(0x8474f,14,36),(0x6fde9,14,44),(0x3b37e,14,50),(0x7258a,15,35),(0xa7dc3,15,44),(23087,15,49),(0x24b5c,15,52),(3938,18,33),(0x72c9e,20,35),(0x1bd75,24,24),(0x36df8,24,36),(0x4837b,25,35),(0xcad1b,26,35),(0x96578,28,35),(0x3a79a,32,35),(0x193140,32,36),(0x2810b,32,50),(0xab84d,32,53),(0x39899,33,35),(4846,33,40),(50710,34,40),(67425,35,38),(0x1d64ee,35,49),(0xa6f68,35,53),(0x29c677,36,44),(0x195502,36,46),(0x18e08,36,47),(0xaa58d,36,52),(8229,40,44),(24633,40,50),(0x85890,44,47),(0x14bc33,44,51),(0x126658,44,52),(0x1b4574,44,53),(0xdca21,45,47),(0xd58c8,46,46),(0x21c7f3,46,53),(0x1dff87,47,48),(0x2b71c,47,49),(0x197d43,47,50),(0x2573d5,47,51),(0x9739c,47,53),(0xb74cd,48,50),(0x17846e,50,51),(0x11caab,50,52),(0x10da72,50,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(760,![0,15,9,31,11,-12,25,-37,-12,-13,-21,7,40]),(1191,![0,9,40,-12,-25,13,-29,15,13,-9,-26,-27,31]),(36932,![0,2,2,-4,2,-2,0,-1,-2,3,0,0,0]),(3682,![0,15,2,-11,-17,-2,-8,2,-2,-16,11,40,6]),(299,![0,3,16,-22,-3,20,18,-40,20,-25,3,-8,-27]),(436,![0,40,6,32,34,-15,2,-38,-15,-14,-15,6,12]),(1970,![0,7,40,-8,5,5,-33,7,5,6,-17,-22,4]),(0x1aa8c,![0,1,2,-2,-1,-1,-1,-1,-1,1,2,4,-1]),(3422,![0,15,-9,-40,11,-9,16,-4,-9,16,-8,-13,7])]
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
theorem conclusion : AffineWireTree.Solves t11655 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11655

namespace W113Vega13.C00.N11658
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11658
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11658.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0xab3e9443d8fea2f6e,0x110211000111,[.raw 2 0x35f5fd5 10 0x12d0207020006012e02]⟩,⟨2,0x6ff4634e438d011cc4,0x1000120111100,[.raw 2 0x1fdf55f 8 0x137022404013002]⟩,⟨2,0x495c7999cb004ceebc,0x112011000011,[.raw 2 0x35f5ff5 25 0x130020a37053505320a2f0a2e0221021a02180212020e1415]⟩,⟨2,0x253cd23bd2951b4d24,0x110201000110,[.raw 2 0x35fdfd7 10 0x12d02012e0207020006]⟩,⟨2,0x27916cb02327ffb990,0x110201000111,[.raw 2 0x35fdfd5 10 0x12d020004012e020704]⟩,⟨2,0x14ad1518c9c6970348,0x1001010111201,[.raw 2 0x1f7757d 8 0x137020004012d02]⟩,⟨2,0x430c0d713d5061474,0x1002100111100,[.raw 2 0x1fdf55f 25 0xa37053505320a2f0a2e0221021a02180212020e1415013002]⟩,⟨2,0x24586642697ea1f91a,0x1000210111100,[.raw 2 0x1ff755f 25 0x13702240405350a320f300f2f052c021f021d021a04121413]⟩,⟨2,0x3771de1b224bf7410e,0x1001010111200,[.raw 2 0x1f7757f 8 0x13702012d020004]⟩,⟨2,0x3dc807b0f7200e52e4,0x110101000210,[.raw 2 0x35ddff7 8 0x12d020137020004]⟩,⟨2,0x3a8a91c511422984,0x111201000011,[.raw 2 0x357dff5 25 0x5350a320f300f2f052c021f021d021a041214130137022404]⟩,⟨2,0x296280ba9b43b932b2,0x110012001111,[.raw 2 0x35f7f55 10 0x1330201360134012e06]⟩,⟨2,0x1eefa48ed6be2dfb46,0x1001210111000,[.raw 2 0x1f7757f 10 0x12e020704012d020004]⟩,⟨2,0xcf756f14f17fb760,0x1110012000111,[.raw 2 0x15f7fd5 10 0x1360201340133012e06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11658.length) := [(0x11b4b3f30cf3348b3c,13,13),(0x18569c5bb8d107d398,13,18),(0x1d94339c5167e730f4,13,32),(0x2dd49c8d0f674845db8,13,35),(0x10e6bf70a1791a7a8b2,13,44),(0xddd6e7b6bbdfa021c2,13,46),(0xae5960333f0f0beea8,14,49),(0x23a14d5b5691afb004,14,50),(0x5b0d3ae146f7c872ac,15,36),(0x6066809f6611a938a6,16,51),(0x55d7a59ebe8541c03e,16,54),(0xcda94cdd7d3e44daf6,16,55),(0x8182befd28d22904da,17,50),(0x3ef4c015b8276d16fc,18,49),(0x2e83bd7ad06db83170,18,51),(0x24145212ebd61950dc,18,54),(0x1dcbd9d8484d0f7446,19,47),(0x2f25c31ef22723ab86,19,54),(0xefb82fa98f72f8d44,21,36),(0x151a904dda8906c9e24,22,36),(0x621af1438b9eb09e98,23,50),(0x8eebd07e600cd64e10,24,24),(0xb320e793871f2d475e,24,44),(0x21c1a29752c83e63a8,24,47),(0xb8bacc5b27c8f9d3ec,24,53),(0x146578eecf62ab69dc,25,32),(0x220d23a77e448c4f94,25,44),(0xf25b006f74cb5f7e1a,25,46),(0x608a6c74b44f4098b6,25,47),(0x1af0011ca8d91bf01c,25,53),(0x14575066b2b8cf52dc0,26,35),(0x6c15b995d93be8c854,26,50),(0xf0fe3938e57b27138,26,53),(0x2589e233d1c45f8a10,26,55),(0x6b3d215286446ea3de,27,44),(0xe6d17153751e958f6,27,53),(0x2d69451cba15f9aa5c,30,35),(0x45c0f7a9cec35cc8e6,30,47),(0xff375dd067569ac9b4,31,47),(0x57e72370176d9c8ab8,31,53),(0x726360b09f28413b0,32,33),(0x16429ecfc0cc626688,32,44),(0x25c5a75fbda8fb80e18,32,46),(0x54216c7c23d0eefde8,32,49),(0xa2ba793f42d42eaab8,32,51),(0x47230969f14dfe5dec,33,33),(0x3bb96d5d4d474862f38,33,35),(0x26585fb8c72de8abd50,33,36),(0x1a12ea6674cece1e08e,33,46),(0x8bd2787afac3b74ed0,33,50),(0x668bd1d373654b4fe,33,51),(0x116ae0ca9bd3bae2166,33,54),(0x1853997fede44a41d88,34,53),(0x1b9376799fb9b1d394,35,38),(0x2a6cc3807eed2a9722,35,39),(0x1b25ebaad682ab04e4,35,41),(0x3369c3a1c1635871d0,35,42),(0x2271082d605ebc5730,36,38),(0x242e804f734e53a106,36,40),(0x7454eee59e4b74f3,38,44),(0x42500320ba81a2b6,40,40),(0x28cc66c30ddc30f9f,40,44),(0x3436a9c845b4a727f,40,52),(0x26f97d0039a606527,42,53),(0x14259b46287fc8d3e4c,44,51),(0xa811afbe8fe7f93135,44,52),(0xab4e85f38262f49b80,44,54),(0x2695744a96b9aafa71f,44,55),(0x13a16aa29f8717a2ea4,45,45),(0x7d4457ee9622e24963,47,49),(0xf9493cdc314cbfe972,47,50),(0x22b2c4d6087a10d5fe5,48,53),(0x23184f09c13d4def85,49,49),(0x47b16edb584d66e2b4,49,51),(0x3070dfd945cd9c8e62,49,52),(0x1ee34cb7cec323c2144,51,51),(0x375927bf4fc396b70e,52,52),(0x469497ea32cc350a9b,53,53)]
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
theorem conclusion : AffineWireTree.Solves t11658 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11658

namespace W113Vega13.C00.N11659
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11659
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11659.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 6 → CachedRows.Data := ![⟨2,0x618b3,0x112011000011,[.raw 2 0x35f5ff5 8 0x13002012e020204]⟩,⟨2,0x37b02,0x110201000110,[.raw 2 0x35fdfd7 10 0x12d02012e0207020006]⟩,⟨2,0x1ae45,0x110201000111,[.raw 2 0x35fdfd5 10 0x12d020004012e020704]⟩,⟨2,0x3476a,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013702]⟩,⟨2,32951,0x110011002111,[.raw 2 0x35f5fd5 6 0x13302012e02]⟩,⟨2,14373,0x2110011000111,[.raw 2 0x35f5fd5 6 0x13602012e02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11659.length) := [(20516,0,0),(39385,0,1),(40349,0,2),(39946,0,3),(40343,0,4),(40790,0,5),(39826,0,6),(41426,0,7),(40765,0,8),(40471,0,9),(41174,0,10),(39742,0,11),(40152,0,12),(0x1497be,0,25),(62638,0,40),(0x10989f,0,44),(0xa3df1,0,49),(0x2d0047,0,50),(20723,1,1),(41417,1,2),(41562,1,3),(40298,1,4),(39741,1,5),(41697,1,6),(39453,1,7),(39734,1,8),(39802,1,9),(39765,1,10),(39755,1,11),(41523,1,12),(21151,2,2),(40601,2,3),(39827,2,4),(40110,2,5),(40002,2,6),(40478,2,7),(40123,2,8),(39917,2,9),(39864,2,10),(39169,2,11),(40795,2,12),(0x82306,2,36),(20839,3,3),(40484,3,4),(40076,3,5),(41169,3,6),(39189,3,7),(40097,3,8),(40526,3,9),(38901,3,10),(41172,3,11),(41500,3,12),(0x917a0,3,13),(0xb0420,3,35),(20320,4,4),(40447,4,5),(40700,4,6),(40187,4,7),(40447,4,8),(40575,4,9),(40429,4,10),(40961,4,11),(40381,4,12),(0xb94aa,4,36),(0x205260,4,44),(0xfe492,4,49),(20325,5,5),(40130,5,6),(40994,5,7),(40657,5,8),(40508,5,9),(40938,5,10),(40251,5,11),(40157,5,12),(20523,6,6),(38917,6,7),(40133,6,8),(40736,6,9),(39048,6,10),(41952,6,11),(40839,6,12),(20895,7,7),(40984,7,8),(40623,7,9),(41307,7,10),(39923,7,11),(39414,7,12),(0x41dd58,7,44),(20344,8,8),(40501,8,9),(40944,8,10),(40263,8,11),(40161,8,12),(20235,9,9),(40786,9,10),(40370,9,11),(40555,9,12),(20655,10,10),(40818,10,11),(38919,10,12),(20436,11,11),(40995,11,12),(0x17a637,11,13),(0x43bed6,11,35),(0x2b6e16,11,47),(20705,12,12),(0x33f9e,12,33),(0x2a5d8,12,47),(52046,13,18),(93957,13,25),(8273,13,30),(36290,13,32),(0xeb056,13,35),(57212,13,45),(0x84b98,13,49),(0x46764,13,51),(74316,13,54),(53607,13,55),(0x870b8,14,35),(0x1619fe,14,36),(41257,14,50),(37373,15,15),(60929,15,26),(0x2486a,17,35),(0x27be8,19,35),(0x417c3,24,24),(42304,24,25),(0x45471,25,32),(21145,25,44),(0x77373,25,47),(12995,25,53),(0x7bad6,26,35),(0xa70b6,26,47),(0xba81d,26,54),(0x22db6,27,35),(0x4a8d3,28,35),(93597,29,54),(0xbdff2,30,35),(0x120a39,32,36),(0xb2281,32,55),(0x1ea3c,33,33),(0xc599e,33,35),(0x208c2,33,54),(0xa5d50,33,55),(0x3b368,34,54),(30738,35,39),(0xb4386,35,48),(0x14fd63,36,47),(0x1ba57c,36,53),(10,40,40),(0x8fb4e,44,48),(0x742be,44,51),(0x145f24,44,52),(0x1ed96b,44,54),(0x6a042,45,47),(0x4281e,46,46),(0x4e7e0,46,52),(0x1f9b79,47,49),(0xaa47f,47,51),(0xa1746,47,54),(0x6b96c,47,55),(0x8c500,48,50),(0x105719,49,53),(0x8ea8b,49,54),(0xc3f28,50,51),(0x1300cc,50,52),(0x199d3a,50,54),(0x262a6,50,55),(0x1f6724,51,53),(0x78c3a,53,54),(0x56cc6,54,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(54607,![2,-3,0,-4,-1,1,-4,4,1,0,4,-2,-3]),(169,![24,-30,-1,-40,-5,14,-37,40,14,2,36,-18,-34]),(809,![9,40,13,-21,-6,2,-37,-14,2,12,-29,32,-25]),(73842,![4,0,-2,-1,1,1,1,-3,1,0,-1,-2,0]),(664,![14,7,40,14,-15,1,-17,14,1,-5,-19,-34,23])]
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
theorem conclusion : AffineWireTree.Solves t11659 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11659

namespace W113Vega13.C00.N11660
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11660
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11660.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,25508,0x112011000111,[.raw 2 0x35f5fd5 8 0x130020204012e02]⟩,⟨2,40554,0x110201000110,[.raw 2 0x35fdfd7 29 0x12d020a360a320a2c01281e24021f021b081a0219061802171e002d19]⟩,⟨2,0x4f24c,0x112011000011,[.raw 2 0x35f5ff5 8 0x13002012e020204]⟩,⟨2,0x288e3,0x110101000120,[.raw 2 0x35ddfdf 27 0x12d020f3605330a2c14240a23081a041902120210040d0a0b1e17]⟩,⟨2,0x24e94,0x110201000111,[.raw 2 0x35fdfd5 23 0x12d02000405360531052c0a24021904180212020f0f11]⟩,⟨2,72203,0x1002100111100,[.raw 2 0x1fdf55f 8 0x12e020204013002]⟩,⟨2,13338,0x1001210111000,[.raw 2 0x1f7757f 23 0x5360531052c0a24021904180212020f0f11012d020004]⟩,⟨2,84916,0x1012011000011,[.raw 2 0x1df5ff5 10 0x12b020136020b020206]⟩,⟨2,0x1dc95,0x1001010111021,[.raw 2 0x1f7757d 27 0xf3605330a2c14240a23081a041902120210040d0a0b1e17012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11660.length) := [(0x1df603,0,0),(10341,0,1),(10045,0,2),(10354,0,3),(10500,0,4),(10373,0,5),(10551,0,6),(10356,0,7),(10383,0,8),(10395,0,9),(10393,0,10),(10219,0,11),(10372,0,12),(0xd7584,0,14),(0x310c9b,0,45),(0x26e264,0,50),(34277,0,51),(0x1bc900,0,52),(5172,1,1),(10401,1,2),(10534,1,3),(10277,1,4),(10331,1,5),(10402,1,6),(10423,1,7),(10335,1,8),(10338,1,9),(10376,1,10),(10628,1,11),(10421,1,12),(6170,2,2),(11502,2,3),(8925,2,4),(9991,2,5),(9386,2,6),(11665,2,7),(9970,2,8),(10007,2,9),(10751,2,10),(11206,2,11),(10444,2,12),(0x185355,2,35),(0xd3efa,2,36),(0x1166a1,2,44),(5935,3,3),(9222,3,4),(9861,3,5),(10275,3,6),(11347,3,7),(9873,3,8),(9891,3,9),(10576,3,10),(11207,3,11),(10328,3,12),(6003,4,4),(10910,4,5),(11185,4,6),(8765,4,7),(10945,4,8),(10896,4,9),(9545,4,10),(9323,4,11),(10337,4,12),(0x5328a,4,25),(0x522a6,4,51),(5298,5,5),(10471,5,6),(9855,5,7),(10616,5,8),(10584,5,9),(10102,5,10),(9890,5,11),(10355,5,12),(5770,6,6),(9239,6,7),(10451,6,8),(10476,6,9),(9812,6,10),(10484,6,11),(10263,6,12),(0x7cd07,6,35),(6159,7,7),(9887,7,8),(9837,7,9),(11433,7,10),(10801,7,11),(10382,7,12),(5288,8,8),(10620,8,9),(10076,8,10),(9864,8,11),(10389,8,12),(5277,9,9),(10114,9,10),(9900,9,11),(10335,9,12),(5555,10,10),(10668,10,11),(10393,10,12),(6064,11,11),(10301,11,12),(0x353e6,11,13),(0x3bce61,11,47),(5183,12,12),(0xaf388,12,51),(0x1c1d3,13,13),(0x32484,13,14),(0x20287,13,18),(0x1a7b9,13,33),(0xbc1f9,13,35),(70377,13,44),(0x5b311,13,45),(0x47412,13,48),(0x220df,13,49),(0x13d003,13,51),(0x98ba4,13,53),(6191,14,33),(0x335ea,14,35),(0x1cd0ea,14,36),(0x543e0,14,44),(0xf1a4a,14,47),(0xaa0d7,14,50),(0xd7dc5,14,54),(0x2a70e,15,25),(0x1b1c3,15,51),(0x4124a,17,35),(94009,18,47),(0xc7e11,19,35),(0x67ce2,21,35),(0x23758,25,33),(0x4002c,25,35),(0x9a385,25,44),(2969,25,47),(0x1d42e,25,53),(0x217a6,28,35),(24243,31,47),(0x7d5a0,32,35),(0x1bd658,32,36),(0x8510c,32,44),(0x2bd31,32,50),(0xb1588,32,54),(91580,33,35),(0x9a8a2,33,36),(0x299a2,33,51),(0x154791,35,49),(0x29c0b0,35,51),(0x1a57aa,36,44),(0x113158,36,46),(0x2aeb18,36,47),(0x1d8f54,36,50),(0x1f2c69,36,53),(0x1983c3,36,54),(29314,40,50),(0xfdf79,44,51),(0x6b318,44,52),(0xbbbe5,45,47),(0x96f7a,47,49),(0x1fb974,47,51),(0x154593,47,52),(0x1456c3,50,51),(0xbc129,50,52),(0x3a4e79,51,53),(0x3fb27,52,53),(0x74396,52,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(16001,![1,-2,0,-4,0,1,-4,4,1,1,4,-1,-4]),(21223,![2,2,4,-3,1,1,-2,-3,1,0,-3,3,0]),(899,![8,-20,-25,-9,-24,7,23,-16,7,5,5,40,-22]),(1133,![2,-5,-34,-37,40,16,10,-35,16,16,-16,-33,1]),(0x24385,![0,0,2,-1,-2,0,-4,3,0,0,2,-2,0]),(1372,![4,5,-24,6,18,-1,40,-34,-1,-1,-18,21,-4]),(2628,![8,-5,0,29,9,1,10,5,1,1,-15,-40,-2]),(3744,![12,0,-40,-9,-1,-5,8,19,-5,-5,24,-10,0])]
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
theorem conclusion : AffineWireTree.Solves t11660 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11660

namespace W113Vega13.C00.N11663
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11663
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11663.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x45239,0x112011000011,[.raw 2 0x35f5ff5 8 0x13002012e020204]⟩,⟨2,4221,0x112011000111,[.raw 2 0x35f5fd5 19 0x5350a340a23021f021b0418020e0f0f012e02]⟩,⟨2,0x1a71d,0x110201000111,[.raw 2 0x35fdfd5 10 0x12d020004012e020704]⟩,⟨2,0x27480,0x110201000110,[.raw 2 0x35fdfd7 10 0x12d02012e0207020006]⟩,⟨2,0x1f653,0x1001210111100,[.raw 2 0x1f7755f 24 0x12a01290128012701261421141a461801af110134022404]⟩,⟨2,86991,0x1002100111100,[.raw 2 0x1fdf55f 8 0x12e020204013002]⟩,⟨2,56803,0x110211001111,[.raw 2 0x35f5f55 22 0x12a01290128012701261421461f141a01af11013302]⟩,⟨2,50784,0x1001210111000,[.raw 2 0x1f7757f 10 0x12e020704012d020004]⟩,⟨2,12183,0x121001000011,[.raw 2 0x377dff5 27 0x13402053505330f2f0a2c0a230220021a021804170a0f0a001917]⟩,⟨2,7777,0x1002110111100,[.raw 2 0x1fd755f 22 0x12a01290128012701261421141a461801af11013402]⟩,⟨2,0x18792,0x1020110111100,[.raw 2 0x1fd755f 27 0x53505330f2f0a2c0a230220021a021804170a0f0a001917013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11663.length) := [(29422,0,0),(59390,0,1),(60258,0,2),(0x3f242f,0,3),(59497,0,4),(59730,0,5),(59384,0,6),(59368,0,7),(59675,0,8),(59688,0,9),(59359,0,10),(59186,0,11),(59261,0,12),(0x49a19,0,25),(0x42c44a,0,36),(0x14a714,0,49),(29781,1,1),(59885,1,2),(59738,1,3),(59493,1,4),(59663,1,5),(59422,1,6),(59454,1,7),(59583,1,8),(59600,1,9),(59414,1,10),(59487,1,11),(59459,1,12),(29559,2,2),(0x9a31c,2,3),(59433,2,4),(59443,2,5),(59549,2,6),(59683,2,7),(59431,2,8),(59369,2,9),(59611,2,10),(60122,2,11),(59906,2,12),(0x736448,2,36),(29364,3,3),(59571,3,4),(59369,3,5),(59697,3,6),(59888,3,7),(59391,3,8),(59312,3,9),(59851,3,10),(60138,3,11),(0x4cfe0d,3,12),(0xa27af,3,32),(5294,3,33),(0x1190fe,3,36),(0x2f4d0,3,50),(0x19eb99,3,51),(0x1e9772,3,53),(29793,4,4),(59508,4,5),(59631,4,6),(59584,4,7),(59564,4,8),(59575,4,9),(59656,4,10),(59494,4,11),(59552,4,12),(29725,5,5),(59593,5,6),(59614,5,7),(59519,5,8),(59522,5,9),(59601,5,10),(59715,5,11),(59657,5,12),(29784,6,6),(59548,6,7),(59575,6,8),(59574,6,9),(59624,6,10),(59418,6,11),(59502,6,12),(0xdd457,6,44),(0x22199d,6,51),(29732,7,7),(59616,7,8),(59660,7,9),(59492,7,10),(59236,7,11),(59390,7,12),(0x8a27c,7,15),(0x20db8e,7,44),(29780,8,8),(59483,8,9),(59606,8,10),(59705,8,11),(59647,8,12),(29777,9,9),(59573,9,10),(59685,9,11),(59719,9,12),(29803,10,10),(59271,10,11),(59348,10,12),(29593,11,11),(59185,11,12),(22581,11,15),(0x8073b,11,31),(0x723f3,11,32),(0x4cadc,11,33),(49532,11,44),(0x213bda,11,47),(0x8631f,11,53),(29654,12,12),(0x8155e,12,24),(0x1c313,12,25),(0x28959,12,26),(0x40f44,13,35),(0x1d450,14,26),(0xbc988,14,35),(0x21258,14,44),(47790,15,24),(5715,15,31),(0xb497b,16,35),(0x38624,17,35),(44128,17,44),(17985,18,18),(82868,18,33),(38578,23,51),(0x23810,24,24),(0x31992,25,32),(0x3e1b5,25,51),(0x14f829,26,35),(0x82f0b,26,36),(0x9c57e,26,47),(0x1bbec,26,53),(0xf8695,31,35),(0x8c112,31,36),(0x746ad,31,44),(0x293f5b,32,36),(0xadd67,32,52),(0xc8ef6,33,35),(0x5fc57,33,36),(0x2ba46,33,53),(0x6f58f,34,53),(67224,35,38),(35222,35,39),(65147,35,40),(51687,35,41),(44032,35,43),(0x161949,35,53),(0x112683,36,44),(0x251abc,36,47),(0x2ab6ae,36,52),(0x1ab3f8,36,53),(7704,38,44),(10231,40,51),(0x147157,44,53),(0x3f324,45,45),(0xb84bc,45,47),(0xb0bbc,45,53),(0xa9592,47,49),(0xa00f4,49,52),(0x9be1e,50,53),(0x11d4c3,52,52),(0x14e6c0,52,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(70547,![2,-3,2,-3,-3,1,-3,4,1,1,1,-2,-4]),(806,![17,30,40,-9,-27,3,-26,-16,3,3,-35,29,4]),(603,![40,9,-21,2,8,7,9,-29,7,7,-21,-28,-24]),(1878,![34,11,-33,-40,0,-9,6,13,-9,-9,12,28,20])]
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
theorem conclusion : AffineWireTree.Solves t11663 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11663

namespace W113Vega13.C00.N11667
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11667
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11667.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 23 → CachedRows.Data := ![⟨2,0xd6bc0e9af465a8eea,0x110102011100,[.raw 2 0x35dfd5f 21 0x1380205373c35012a0a244623161f2e190e0e7811]⟩,⟨2,0x9d864f4160207c4f4,0x110201000111,[.raw 2 0x35fdfd5 10 0x12d020004012e020704]⟩,⟨2,0xc5962d68df1d2289c,0x1002110111100,[.raw 2 0x1fd755f 22 0x12a01290128012701261421141a461801af11013402]⟩,⟨2,0x1ccdc1292e3e63098,0x1020110111100,[.raw 2 0x1fd755f 19 0x52f052c022002190218040f0a000a0f013402]⟩,⟨2,0x6912835d23e781a3a,0x1200110111100,[.raw 2 0x1fd755f 8 0x136022404013402]⟩,⟨2,0x31df3ed09f9faaf5a,0x1002100111100,[.raw 2 0x1fdf55f 23 0x53805350a330221021a0218021602110a021413013002]⟩,⟨2,0x523f0f41aea3cf78c,0x112011000011,[.raw 2 0x35f5ff5 23 0x13002053805350a330221021a0218021602110a021413]⟩,⟨2,0x1e56024a97d5aa2e00,0x110101000021,[.raw 2 0x35ddffd 23 0x134022404053805360531052f052e061a021902100f11]⟩,⟨2,0x4caf359ad38b08bfe,0x1021011000011,[.raw 2 0x1f75ff5 8 0x12b020138022204]⟩,⟨2,0x3a1a62a7f05b077a0,0x110211000111,[.raw 2 0x35f5fd5 10 0x12d0207020006012e02]⟩,⟨2,0x1067f1534568cddc82,0x120100111100,[.raw 2 0x37df55f 8 0x138022204012b02]⟩,⟨2,0xf4d839dd3159ee08,0x1100210111100,[.raw 2 0x17f755f 33 0x1360224043737193537341e3301872f1e2c01281e1d0c1c0a1714166e0001d719]⟩,⟨2,0x6e7f7956034da509e,0x10101000210,[.raw 2 0x3dddff7 8 0x12f020136020004]⟩,⟨2,0x200e0b548ad6f9ca,0x1001210111000,[.raw 2 0x1f7757f 10 0x12e020704012d020004]⟩,⟨2,0x444a07e1c890e3e90,0x1001210111001,[.raw 2 0x1f7757d 29 0xa3705360533052e052c012814240a220221061a041814002319012d02]⟩,⟨2,0x7f21a3362fa70f9ba,0x1001012100011,[.raw 2 0x1f777f5 21 0x5373c35012a0a244623161f2e190e0e7811013802]⟩,⟨2,0x2423b8806e0bfce16,0x1001200110001,[.raw 2 0x1f7f5fd 25 0x1330200040f3805350a31052d081f021a0419021804101913]⟩,⟨2,0xac11c06644b40df96,0x11201000011,[.raw 2 0x3d7dff5 33 0x3737193537341e3301872f1e2c01281e1d0c1c0a1714166e0001d7190136022404]⟩,⟨2,0x7e6cae91dcac12852,0x112001000011,[.raw 2 0x35fdff5 22 0x13402012a01290128012701261421141a461801af11]⟩,⟨2,0x2b9dbc4d8659b7d98,0x1021010100011,[.raw 2 0x1f777f5 8 0x12b022204013802]⟩,⟨2,0x86fda158f785561a,0x1001210100011,[.raw 2 0x1f777f5 33 0x182372d355532552c052a01dc2401b422221a1a190810020e2800029819013802]⟩,⟨2,0x3f8ce54f12fed626,0x110211001111,[.raw 2 0x35f5f55 22 0x12a01290128012701261421461f141a01af11013302]⟩,⟨2,0x3868853623d23cd6,0x10211001110,[.raw 2 0x3df5f57 27 0x53805310a2f052c0a240a23041f021904180a030f150132020004]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11667.length) := [(0x6137197a09d47236c,0,40),(0x15692025cb7f54a6a,7,40),(0x445bce6c0d379fe90c,12,26),(0x6a290e972ef0eac54,13,13),(0xeeed076e173613514,13,18),(0x512284cc2ae2f030c,13,25),(0x3005e88283b1ef8d8,13,31),(0x17f1fcc22216561a2a,13,44),(0xae16d1ad01437f20,13,52),(0xebb7a05e78c8eb13e,13,53),(0x196b543c8a696fb204,14,14),(0x2fdf574d329b948bc,14,16),(0x3df9eb40a49e6dc238,14,34),(0x20e6b35ff4031ce596,14,44),(0x866c8a332ddc0f4a,14,49),(0x8d2d72636cbbed688,15,31),(0xb35f204e3aeeb2cf0,15,54),(0x15b4fdf080348f1eda,16,56),(0x17482fa5d129427d8e,18,51),(0x28a19f87b4544299c,19,52),(0x2444e72eaff27d0f2a,19,56),(0x3097c03468df83426c,20,35),(0x37e1c4b4046318ece2,21,53),(0x1821efe76d79e5a5fc,22,31),(0x1157b018d0d34e06a8,22,36),(0x49f4d05a79812f9f4,23,35),(0x56ce2290c7de99b40,24,24),(0x21c50a803a80d130c,24,32),(0x42fc90473b74170d7e,24,53),(0x953f4c26556f028dc,25,25),(0x18141efbe36f8e7968,25,33),(0x1751e3e5fd59586626,25,44),(0x26c6335ba0ca74d830,25,49),(0x19f3d5ffbee08dc3c2,25,53),(0xc6b2776153666f3824,26,35),(0xfed265f8ccf611424,26,54),(0x2c03449e1ffc343d6,27,49),(0x1bc0277fd31a5714c4,27,55),(0x2fc524dbb84dc0288,28,36),(0x17e3169d2e20cb7972,28,56),(0x4761a80869c33122da,29,52),(0x569df8038ccfe619e,29,53),(0x1a615c48d9fc852a4,29,56),(0x42e6d2e7c126851670,30,56),(0x8c73fe7feec267626,31,44),(0x9b13c113e5eaa6500,31,47),(0x15fa09a6e69e90ca68,33,33),(0x33a468c799387556b4,33,53),(0x768ac6967439d956,33,56),(0x4090cc44cd803c278,35,38),(0x2f399cf476e084790,35,39),(0x2911e0440a05c23a,35,40),(0x1583759c546611fb86,35,41),(0x9091e7019f940088c,35,42),(0x8ce0183d9609dc566,36,38),(0xe13bb43fbea76052e,36,41),(0x4a2229e8607711ef2,36,42),(0x2f14815959c6723aa,38,53),(0x738fb8b495b8eb46,38,55),(0x1c34429b11e91e6b,39,47),(0x77a972bf65c0d9,40,40),(0x6ca2f1acc69e86e9,40,55),(0x2152e355e79c67144,41,53),(0x24c4e8868099933ee,42,47),(0x2f9a0b035656103fd,42,55),(0x47e8db43db52a918c,45,45),(0x1cca210e5d34b511a5,46,56),(0x36f95babc4bab742b3,51,55)]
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
theorem conclusion : AffineWireTree.Solves t11667 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11667

namespace W113Vega13.C00.N11668
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11668
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11668.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x25a6597b0,0x112011000111,[.raw 2 0x35f5fd5 8 0x130020204012e02]⟩,⟨2,0x827d179ef70,0x112011000011,[.raw 2 0x35f5ff5 19 0x130020535053302210220021a0218020e0a0f]⟩,⟨2,0xd8937732528,0x1001010110021,[.raw 2 0x1f775fd 10 0x138020404012d020304]⟩,⟨2,0x27b32ca2c34,0x1001210111100,[.raw 2 0x1f7755f 24 0x12a01290128012701261421141a461801af110134022404]⟩,⟨2,0x6cf577ff1c6,0x1002100111100,[.raw 2 0x1fdf55f 19 0x535053302210220021a0218020e0a0f013002]⟩,⟨2,0x19438f3810e,0x1002110111100,[.raw 2 0x1fd755f 22 0x12a01290128012701261421141a461801af11013402]⟩,⟨2,0xe5d92683ce,0x1001010200110,[.raw 2 0x1f77fd7 31 0x1380136012f060a3705350534053302281e243c231422122106200a003717]⟩,⟨2,0x115e219668,0x1001010200011,[.raw 2 0x1f77ff5 22 0x13802012a012901280127012614214620141a01af11]⟩,⟨2,0x4abcb45876e,0x110201000111,[.raw 2 0x35fdfd5 10 0x12d020004012e020704]⟩,⟨2,0x246290d591e,0x110101001120,[.raw 2 0x35ddf5f 10 0x12d0203040138020404]⟩,⟨2,0xad56ee76aa4,0x110101211100,[.raw 2 0x35ddd5f 22 0x12a012901280127012614214620141a01af11013802]⟩,⟨2,0x406e6cf3058,0x112001000011,[.raw 2 0x35fdff5 22 0x13402012a01290128012701261421141a461801af11]⟩,⟨2,0x355ebc538e,0x1001200110001,[.raw 2 0x1f7f5fd 31 0x13302000405360f310a2f0a240221081f0219021802110210020f14031e19]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11668.length) := [(0x18e8bb4286fc,0,24),(0x9bb7d6f7510,0,26),(0x3e9cb063458,0,27),(0x6a62427d7d0,0,31),(0x17b0b45dd5c8,0,55),(0x74c739b70b4,2,56),(0xac064e134088,3,12),(0x936b4fe8bcc,3,15),(0x1bfce1ab42a4,6,13),(0x853578b0367c,7,35),(0x1c42159252c,7,40),(0x4d07d597a87c,7,48),(0x24128e94e0ac,12,33),(0x53b2c59a718,13,18),(0x1eaf4e62034,13,25),(0x4365b464fa8,13,32),(0x3dfeb07fcb4,13,35),(0x13222fdf93e,13,40),(0xdbc2ddc6922,13,52),(0x26666e9d288,14,14),(0xaa570a8a960,14,15),(0x2787a6b80a8,14,16),(0x4780f535a7a,14,31),(0x1022ab32f194,14,35),(0x6fda46c4528,14,36),(0x609c662e65e,14,45),(0xdeec55bd526,14,47),(0x1817d36cea3c,14,53),(0x822c21de3b2,14,54),(0x51429f74a8,15,23),(0x629963517b8,15,31),(0x33e7d78899cc,15,35),(0x4bcf0df9128,17,47),(0x4bcf0df9128,17,54),(0x88cf2baab40,18,33),(0x536aa530d78,23,36),(0x820432544,23,40),(0x112436fdca78,24,24),(0x33350d2f344,24,31),(0x390887222cac,24,35),(0x60cc75858c00,24,36),(0x33c7cec063d0,24,53),(0x693aee54f0,24,56),(0x51429f74a8,25,25),(0x320dc80deec4,25,35),(0x3cb19b0c3198,25,51),(0x1b210da96c,25,52),(0x2a2aeeecd90,26,26),(0x50ba3560fa0,26,54),(0x6439e4c29f2,31,35),(0x58c242a5a5c,31,44),(0x1900f4f1b1a8,31,47),(0x39242ac9121,31,51),(0xacadb2a8865,31,53),(0x83ecafb07dc,31,56),(0x5d078ceacc8,32,32),(0x3587d0923c58,32,36),(0x17bb0336912,32,40),(0xb1dcafb1736,32,45),(0x66dbfb7c6d0,32,49),(0x7956fad49e8,32,50),(0x1471499f00c8,32,52),(0x22b4e300782c,32,53),(0xc66234cc24,33,33),(0x2b4da4ac8b64,33,36),(0x10e8b033bd38,33,54),(0x18394378020,35,47),(0x1078c55484c4,36,44),(0x40fad585d4,38,47),(0x24f56bb4d2,39,47),(0x83c62aa4262,47,49),(0x6904670a008,47,53),(0x1417b0e5a962,51,54),(0x3ea9884af4a,53,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 68
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t11668 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11668

namespace W113Vega13.C00.N11669
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11669
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11669.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x5f0d54341c,0x1001010111120,[.raw 2 0x1f7755f 29 0x5370f360f310f2f0a2e04210c1a0619041804100a0328170134022404]⟩,⟨2,0xeff8893e6,0x1001210111100,[.raw 2 0x1f7755f 24 0x12a01290128012701261421141a461801af110134022404]⟩,⟨2,0x5226c341c6,0x110201000110,[.raw 2 0x35fdfd7 10 0x12d02012e0207020006]⟩,⟨2,0x4c16285ef4,0x110201000111,[.raw 2 0x35fdfd5 10 0x12d020004012e020704]⟩,⟨2,0x1a1d7f6902,0x112011000011,[.raw 2 0x35f5ff5 27 0x130020537053505340a33052f0421021a0818021604110a001e17]⟩,⟨2,0x8ce335aa7c,0x110201000011,[.raw 2 0x35fdff5 24 0x134022404012a01290128012701261421141a461801af11]⟩,⟨2,0x4098053e8e,0x1020110111100,[.raw 2 0x1fd755f 19 0x52f052c022002190218040f0a000a0f013402]⟩,⟨2,0x90025395c8,0x1002100111100,[.raw 2 0x1fdf55f 27 0x537053505340a33052f0421021a0818021604110a001e17013002]⟩,⟨2,0x1608617b9e,0x1001200111101,[.raw 2 0x1f7f55d 29 0x537053505340a33052f0421021a08180216041146001e170131022404]⟩,⟨2,0x2df25d586e,0x1020100111100,[.raw 2 0x1fdf55f 29 0x1e370f331e2f052c01281e2404210220061a061804160a002d19013002]⟩,⟨2,0x1cb511d35a,0x110211001111,[.raw 2 0x35f5f55 22 0x12a01290128012701261421461f141a01af11013302]⟩,⟨2,0x2fa97630a2,0x1001210111001,[.raw 2 0x1f7757d 10 0x12e0207020006012d02]⟩,⟨2,0x82f4eae76,0x1001200111001,[.raw 2 0x1f7f57d 10 0x12e020004012d020704]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11669.length) := [(0x16e8c9728,0,40),(0x1b622ab53c,0,42),(0xd78b65e10,0,50),(0x5d5ad85f84e,0,51),(0x3d5e7615a2e,0,52),(0x43e1cc653dc,2,35),(0x8fec97fd430,2,36),(0x54d721bc0b4,2,53),(0x469ec5c0a94,3,25),(0x564eb3bb9b0,3,55),(0x6d13f25190,4,18),(0x17b8008fa0,4,40),(0x535672af692,4,49),(0x78611cfeca4,4,52),(0xe59b854360,4,53),(0x15a5131aacc,7,35),(0x9035f6ad40,7,40),(0x3173beededc,7,53),(0x8430c4815a,13,51),(0x6c2c432158,13,52),(0x525ab49e,13,55),(0x21efa718048,14,35),(0x13990c89284,14,36),(0x2563d918da0,15,35),(0x16a91acd4d6,16,47),(0x166870fb89e,16,54),(0x624d32afe6,16,55),(0x158df0968,17,47),(0x2b1be12d0,17,55),(0x2757b1ea18,18,33),(0x6c987d19a8,23,23),(0x86525ad590,23,24),(0x2f0ae371cd8,23,55),(0xf42a8ecfa4,24,24),(0xcc710c2ae,24,47),(0x9d1fd4c210,24,55),(0x8eeaa25e30,25,25),(0x751da83c00,25,26),(0x19491ae614,25,30),(0x89ceb7d0fc,25,33),(0x1d72b55a600,25,35),(0x19beae74050,25,36),(0x52a2f473a2,25,46),(0x11a095558d8,25,49),(0x10c417b6dc8,25,53),(0x1aa1bc66ee0,25,55),(0x630b9ac850,26,31),(0xd930fa3350,26,32),(0x3755043cf24,26,36),(0x7741660ed2,26,47),(0x82af97c818,26,54),(0x278aee0b18a,26,55),(0x3755043cf24,27,35),(0x9eefeb85aa,30,47),(0xb525fd7d54,31,31),(0x16c6050b7d4,31,35),(0x54273c5d4,31,47),(0x391aaedbcc,31,54),(0xe35ca59bb0,31,55),(0x6c987d19a8,32,32),(0x6c7ddbb298,32,33),(0x658a6d20578,32,36),(0x9fbe0a0ede,32,46),(0x26bdb940572,32,49),(0x8bc73a676,32,50),(0x2258fe9233c,32,51),(0x21eb7ddfea0,32,53),(0x125e5c94c0,33,33),(0x3061a106f08,33,36),(0x1a6e39677de,33,55),(0x2ef01575c04,35,54),(0x6bc5b2f08,36,54),(0x1694711c68,38,55),(0x98afc9287,39,55),(0x19ad0832c39,45,54),(0x19e2eb0c3bd,53,54),(0x35e2d9784,54,54),(0x47000d1a78f,55,55)]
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
theorem conclusion : AffineWireTree.Solves t11669 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11669

namespace W113Vega13.C00.N11671
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11671
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11671.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0xf530b34088a8,0x110201000110,[.raw 2 0x35fdfd7 10 0x12d02012e0207020006]⟩,⟨2,0x15f039e9cf46c,0x112011000011,[.raw 2 0x35f5ff5 19 0x130020535053302210220021a0218020e0a0f]⟩,⟨2,0x5fbdd16183f8,0x110201000111,[.raw 2 0x35fdfd5 10 0x12d020004012e020704]⟩,⟨2,0x158f1c786be6e,0x110201000011,[.raw 2 0x35fdff5 24 0x136020b04012a01290128012701261421141a461801af11]⟩,⟨2,0x155672ffa56dc,0x110211000111,[.raw 2 0x35f5fd5 10 0x12d0207020006012e02]⟩,⟨2,0x2c7d487a7d784,0x1001210111100,[.raw 2 0x1f7755f 24 0x12a01290128012701261421141a461801af110136020b04]⟩,⟨2,0x9cf4b01d7330,0x112001000011,[.raw 2 0x35fdff5 22 0x13402012a01290128012701261421141a461801af11]⟩,⟨2,0x8513e4f3d534,0x1020110111100,[.raw 2 0x1fd755f 17 0x536052b0220021a0218040f0a0d013402]⟩,⟨2,0x889c28b2e202,0x121001000011,[.raw 2 0x377dff5 17 0x134020536052b0220021a0218040f0a0d]⟩,⟨2,0x13192f4dc7e6,0x110201010011,[.raw 2 0x35fddf5 21 0x136020b02040605370a350a23021f021b06180f0d]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11671.length) := [(0x431cc834952c,0,40),(0xff4a63157450,0,53),(0x51420d331f349c,2,36),(0x157275d26303ba,2,49),(0x1fb4e9592bca2,2,50),(0x1fafc5b2b17d2,2,53),(0x1fb4e9592bca2,2,54),(0x79d6068b1089c,3,13),(0x257d4e46bb6ac,3,23),(0x8b74b182c9980,3,24),(0x32695a27af042,4,47),(0xcba8aa7097df8,4,53),(0x135c5ff6bca83e,7,44),(0x1bca1307592cb6,7,54),(0xb65babe8971c,11,32),(0x13a70932e09818,11,33),(0x1e16809ebc2d8,13,13),(0xb58335bac40c,13,23),(0x9fb9b8e418b4,13,24),(0x3964590ecdfd8,13,32),(0x4d4d54c8c4434,13,35),(0xfded1f9dc438,15,49),(0x249adfa522c6,15,55),(0x3856bac68d5c,16,32),(0x3b644be6af4de,16,55),(0xcc4864f9854,23,40),(0x56376e3e6d154,24,24),(0x1cf27d4bc4ea,24,40),(0x404f0d0b333a4,24,55),(0x18d6bea5d9078,25,33),(0x5158e7cf35c6c,25,35),(0x13400b3097340,25,44),(0x794a39fc28b0,25,46),(0x13400b3097340,25,50),(0x584b2bd3db66c,25,51),(0x18baa219e275a,25,52),(0x3f1115847b0d6,25,53),(0x1eccdeb42520,26,32),(0xd63d0951ff514,26,35),(0x291f7b8fa9396,26,49),(0xa0175c36403e0,26,55),(0x4449036793524,27,35),(0x2fbc1cb96c158,27,49),(0x67660474399e,27,55),(0x1f06808a7e150,30,35),(0x6f99dff104d0,30,55),(0x1195ebcabcc520,31,35),(0x2b638a0db4fe8,31,36),(0x100cf0d03e458,31,54),(0x8fedc744ec48,31,55),(0xb98cc8159a2a8,32,35),(0xcba64f95c9570,32,36),(0xb2584ad57ece,32,44),(0x3fa490eb3b514,32,46),(0x572a74e13340,32,50),(0x72883f5bcc160,32,53),(0x225a38d3e5a0c,33,33),(0xcc162603be800,33,35),(0x659a8b0473a5c,33,36),(0x810092aae132,33,49),(0x4a7ef62b07a4,33,50),(0x91d3482976f58,33,54),(0xd66fcb6c4a64,34,49),(0x42aa7a2f07738,34,55),(0xe7ebe8ac5ec2,35,38),(0x10c2cea68235c,35,41),(0xce89dc324058,36,49),(0x3337028bf8942,36,52),(0x5e9da25e1c5b,40,55),(0x1e94706365d6,42,55),(0x291fc700f12ec,45,49),(0x7b9f7f6ce87ae,48,54),(0x1712fc06eed0f,48,55),(0x7b9f7f6ce87ae,50,52)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0xc0806fe5e808,![3,-1,-1,-2,-1,1,-3,3,1,0,1,1,-4])]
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
theorem conclusion : AffineWireTree.Solves t11671 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11671

namespace W113Vega13.C00.N11674
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11674
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11674.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,92658,0x1002100111100,[.raw 2 0x1fdf55f 19 0x535053302210220021a0218020e0a0f013002]⟩,⟨2,0x1bf29,0x1002110111100,[.raw 2 0x1fd755f 22 0x12a01290128012701261421141a461801af11013402]⟩,⟨2,24642,0x112011000011,[.raw 2 0x35f5ff5 19 0x130020535053302210220021a0218020e0a0f]⟩,⟨2,41670,0x1100120111100,[.raw 2 0x17df55f 10 0x1390201380136013106]⟩,⟨2,99680,0x1200110111100,[.raw 2 0x1fd755f 6 0x13902013402]⟩,⟨2,0x23481,0x110201000111,[.raw 2 0x35fdfd5 32 0x12d02000432392d3719361931192e192c01280a191c1808170810080d018c19]⟩,⟨2,99469,0x110101000120,[.raw 2 0x35ddfdf 29 0x12d0219391e37322c142314220a21021f0a1a181902120210280b5519]⟩,⟨2,16096,0x1001210111100,[.raw 2 0x1f7755f 24 0x12a01290128012701261421141a461801af110136020b04]⟩,⟨2,0x1acc4,0x21011000011,[.raw 2 0x3f75ff5 21 0x1380136013106053505330a230421040f020e0a0d]⟩,⟨2,42785,0x110211000111,[.raw 2 0x35f5fd5 12 0x1390130012f020008012e02]⟩,⟨2,0x1cfff,0x1001010111120,[.raw 2 0x1f7755f 21 0x5390a31052f052e0220081a0a0c0f0f0136020b04]⟩,⟨2,18855,0x1001010111021,[.raw 2 0x1f7757d 29 0x19391e37322c142314220a21021f0a1a181902120210280b5519012d02]⟩,⟨2,51911,0x1001010111201,[.raw 2 0x1f7757d 6 0x13802012d02]⟩,⟨2,24700,0x110211001111,[.raw 2 0x35f5f55 22 0x12a01290128012701261421461f141a01af11013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11674.length) := [(39891,0,0),(80042,0,1),(79740,0,2),(79462,0,3),(80010,0,4),(79515,0,5),(79648,0,6),(79156,0,7),(79539,0,8),(79504,0,9),(79372,0,10),(79780,0,11),(79770,0,12),(40331,1,1),(80006,1,2),(79270,1,3),(80794,1,4),(79384,1,5),(79666,1,6),(78394,1,7),(79406,1,8),(79414,1,9),(78922,1,10),(79998,1,11),(80078,1,12),(39868,2,2),(79474,2,3),(80105,2,4),(79549,2,5),(79595,2,6),(79129,2,7),(79519,2,8),(79551,2,9),(79336,2,10),(79748,2,11),(79754,2,12),(0xd4054,2,47),(0x481c28,2,57),(39854,3,3),(0x6633ab,3,4),(79675,3,5),(79585,3,6),(79986,3,7),(79647,3,8),(79699,3,9),(79820,3,10),(79472,3,11),(79463,3,12),(0x4a70e,3,13),(11783,3,33),(0x3980e,3,56),(0x304aa9,3,57),(40550,4,4),(79374,4,5),(79654,4,6),(78108,4,7),(79390,4,8),(79363,4,9),(78749,4,10),(80089,4,11),(0x54a636,4,12),(39829,5,5),(79587,5,6),(79807,5,7),(79644,5,8),(79643,5,9),(79734,5,10),(79548,5,11),(79493,5,12),(39820,6,6),(79595,6,7),(79591,6,8),(79605,6,9),(79601,6,10),(79617,6,11),(79643,6,12),(6815,6,33),(86772,6,54),(0x7151b,6,55),(40571,7,7),(79865,7,8),(79810,7,9),(80524,7,10),(79146,7,11),(78988,7,12),(39802,8,8),(79695,8,9),(79731,8,10),(79533,8,11),(79557,8,12),(39791,9,9),(79774,9,10),(79576,9,11),(79504,9,12),(40061,10,10),(79328,10,11),(79298,10,12),(39868,11,11),(79802,11,12),(39899,12,12),(0x5b3a9,12,13),(58072,12,33),(29920,13,13),(58345,13,33),(0x8fd80,13,35),(66296,14,31),(0xe795f,14,35),(0x5c9d9,14,36),(0x3d823,14,47),(0x2640e,14,54),(37668,15,25),(0xc5d57,15,57),(64218,16,35),(0x5038b,16,56),(74306,22,56),(0x40d79,24,56),(61223,25,32),(0x34189,25,35),(0x5fd14,25,51),(0x379f0,25,53),(0x23e7f,25,55),(78683,25,56),(19758,26,32),(0x1a8d9a,26,35),(93922,26,56),(0x22d9f,30,35),(5216,30,56),(61937,31,31),(0x12eaba,31,35),(0xc1891,31,47),(0xbcf5e,31,57),(0x21510,32,33),(0x1f47b2,32,35),(0x22c25,32,44),(0x9a844,32,46),(0xae609,32,51),(36496,32,53),(0x5bf1c,32,54),(0x40dd8,32,55),(0x1f90a,32,57),(0x81f26,33,35),(0xfa5b4,33,36),(0x2c05f,33,54),(0x224272,34,47),(0x98a92,34,49),(0x450cfa,35,43),(0x347b4,35,44),(0xb66c9,35,47),(0x522d26,35,57),(0x27383d,36,56),(0xd98a9,44,47),(0x106263,44,56),(0x12cfff,47,47),(0x5027a,47,49),(0x225499,47,53),(0x4605e,47,56),(0x206dfd,47,57),(0x4ec93,49,51),(0x472fd,49,53),(0x166b8d,53,56),(0x26ff24,53,57),(0x43f13,55,56),(3191,57,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x1a2f7,![2,0,2,-4,0,1,-3,0,1,1,-1,2,-3]),(41700,![1,3,1,-1,4,-1,0,-4,-1,-1,-2,1,2]),(600,![12,32,12,-10,39,-6,1,-40,-6,-6,-23,12,15])]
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
theorem conclusion : AffineWireTree.Solves t11674 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11674

namespace W113Vega13.C00.N11678
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11678
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11678.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0xeb4229bc,0x112011000011,[.raw 2 0x35f5ff5 23 0x13002053b053805370a33052d02210418021602111413]⟩,⟨2,0xb0cb9bc3,0x110201000111,[.raw 2 0x35fdfd5 29 0x12d020004053c0f37053505310a240219061804170210020f040d1e17]⟩,⟨2,0x37c7add9,0x1002110111100,[.raw 2 0x1fd755f 22 0x12a01290128012701261421141a461801af11013402]⟩,⟨2,0x31e79893,0x1001210111100,[.raw 2 0x1f7755f 24 0x12a01290128012701261421141a461801af110134022404]⟩,⟨2,0x3ac1855f,0x10201000111,[.raw 2 0x3dfdfd5 27 0x1380136012d06053c053705320531021f021902180212020f0a13]⟩,⟨2,0xafeecab0,0x1020110111100,[.raw 2 0x1fd755f 25 0x5381e36052f052c012602200a1a02190218100f2815013402]⟩,⟨2,0xd2d3a48,0x1120110111100,[.raw 2 0x17d755f 22 0x12a01290128012701261421141a460f01af11013902]⟩,⟨2,0x85af9e46,0x1001010111201,[.raw 2 0x1f7757d 6 0x13802012d02]⟩,⟨2,0x376c66b2,0x1001010111020,[.raw 2 0x1f7757f 23 0xf3c0a370531052e052d0220061902180a11012d020004]⟩,⟨2,0x3c173cf,0x112001000011,[.raw 2 0x35fdff5 22 0x13402012a01290128012701261421141a461801af11]⟩,⟨2,0x95691af,0x10201000011,[.raw 2 0x3dfdff5 17 0x13602193201260a1f0a1a02180a0b1e0d]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11678.length) := [(0x12b09827c8,2,35),(0x186dcbd9c,2,53),(0x3cf12ad4,2,55),(0x7a36bb35e,4,52),(0xe04e60840,4,54),(0x1b7f299c4,4,57),(0x3387dbd5e8,7,35),(0x1c942758,7,40),(0x54cbc684,7,42),(0x14eaab244,7,48),(0x2c6cc8f8a,7,54),(0x1145e9e502,7,57),(0x108d78b48,11,26),(0xf8bdd67c,15,25),(0xdd4369bc,15,32),(0x2bfdc5390,15,60),(0x4870dc4c,17,60),(0xda22087c,18,32),(0x18a8e7f34,21,36),(0x3216140,23,32),(0x3c7cea0b8,24,24),(0x1e3e7505c,24,25),(0x25289053a,24,32),(0x507f1a21e,24,60),(0x872eed82,25,25),(0x15cb862da,25,26),(0x33db27f1a,25,32),(0x5fd07657c,25,46),(0x4870dc4c,25,50),(0xb181829f,25,51),(0x731dccf2,25,56),(0x367ccf721,25,59),(0x15b8630d3,25,60),(0x24256d1a2,26,60),(0xf97d0f38,27,36),(0x116ef50e4,28,36),(0x7d8581ee,30,60),(0xe890e8ac,31,36),(0xed1b420,31,45),(0x21fa4904a,31,47),(0x175459b7e,32,32),(0xe0c0e6fe,32,36),(0x64477fa7a,32,46),(0x229288856,32,55),(0x74ab70079,32,60),(0x7d8581ee,33,60),(0x4b3308a60,34,56),(0xdf294ad0e,35,45),(0x93c751c92,35,47),(0xa521de08c,35,48),(0x8197aba,38,49),(0xc8d59cb,38,60),(0x2cbe287c,40,49),(0x909c3ac,40,56),(0x7133bf0,42,47),(0x8197aba,42,49),(0x16bafbb,42,56),(0x7808bac5e,45,45),(0x28325665d,45,47),(0x3e9d9b475,45,55),(0x3782e5f8d,46,60),(0x13817f843,47,52),(0x3340640cd,47,53),(0xa7555922,49,53),(0x2c8065cbe,50,56),(0x76d505351,52,56),(0x162fb7210,53,56),(0x54b2bc31b,54,56),(0x4f0bee557,58,60)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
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
theorem conclusion : AffineWireTree.Solves t11678 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11678

namespace W113Vega13.C00.N11680
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11680
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11680.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 23 → CachedRows.Data := ![⟨2,0x35f5f2b0355c31619e3a98,0x112011000011,[.raw 2 0x35f5ff5 21 0x13002053b05370a3302210418021602110a021411]⟩,⟨2,0x1ba7195c18ff4229e10e04,0x1001012010011,[.raw 2 0x1f77df5 19 0x13d020f350a2414230a20041f021b040e190f]⟩,⟨2,0x3ad6316de01e32d7de4276,0x12001000011,[.raw 2 0x3dfdff5 17 0x13902193201260a1f0a1a02180a0b1e0d]⟩,⟨2,0x776659fcbeee2872c72780,0x112001000011,[.raw 2 0x35fdff5 22 0x13402012a01290128012701261421141a461801af11]⟩,⟨2,0x95f4dfadb7acf68e095ae,0x1001010111201,[.raw 2 0x1f7757d 6 0x13802012d02]⟩,⟨2,0x5457b29bb8c359eb1395b4,0x1001010110021,[.raw 2 0x1f775fd 25 0x13d022204053d0f3b0f3705310f2d0220041f021802101913]⟩,⟨2,0x4a2ca4ab3bd441f94c2cf2,0x21001000011,[.raw 2 0x3f7dff5 22 0x13902012a0129012802261421141a0a103c0f01af11]⟩,⟨2,0x1a2b891b00132a3263075a,0x1001210111000,[.raw 2 0x1f7757f 23 0x1e3d1e37053501280a180a10020f0a073c11012d020004]⟩,⟨2,0x2ce3a99626281a05c0e924,0x1001010112101,[.raw 2 0x1f775dd 12 0x13802013b01370131022408]⟩,⟨2,0x2618b0f2d4321df017588a,0x1002100111100,[.raw 2 0x1fdf55f 21 0x53b05370a3302210418021602110a021411013002]⟩,⟨2,0x383ac31df419a57a54c1e,0x110201000111,[.raw 2 0x35fdfd5 23 0x12d0200041e3d1e37053501280a180a10020f0a073c11]⟩,⟨2,0x1df71b667d0dd453bc2318,0x1001010111120,[.raw 2 0x1f7755f 31 0xf3d0a3b0a3705330f310a2d0a2304200e1a06180410020f23190136020b04]⟩,⟨2,0x29978da70453fdb5d03cc4,0x1001011010021,[.raw 2 0x1f75dfd 23 0x13d02053b0a3705340a2d14220220021f021a04101413]⟩,⟨2,0x97aa355a5d35b8efec98e,0x1020110111100,[.raw 2 0x1fd755f 25 0x5381e36052f052c012602200a1a02190218100f2815013402]⟩,⟨2,0xeec2bdb234626c5b9457c,0x110211000110,[.raw 2 0x35f5fd7 27 0x12d0207040f3805370f3605350a32052c0221021a0412020f1915]⟩,⟨2,0x1c55fe85c1bb5e4b14c20c,0x110211000111,[.raw 2 0x35f5fd5 10 0x1300224020206012e02]⟩,⟨2,0x5c92aff915f2fd5a14253c,0x110201000011,[.raw 2 0x35fdff5 24 0x136020b04012a01290128012701261421141a461801af11]⟩,⟨2,0x1d9704c4797f853ebd1566,0x1002010111101,[.raw 2 0x1ff755d 15 0x138021e351e311e2d0127161d550b]⟩,⟨2,0x10bf8dfcdeaf2ab33680d2,0x1101210111000,[.raw 2 0x177757f 35 0x323d323732352d322d3101281c1f121a0a190a180812260f01a00b01911b0136020204]⟩,⟨2,0x4fadcee1693c1c1911a20a,0x110102101100,[.raw 2 0x35df75f 19 0xf350a2414230a20041f021b040e190f013d02]⟩,⟨2,0x1b6a1b830cd0297b96d926,0x110101001120,[.raw 2 0x35ddf5f 25 0x53d0f3b0f3705310f2d0220041f021802101913013d022204]⟩,⟨2,0x83664dfe731cdd756ee20e,0x110101201100,[.raw 2 0x35ddf5f 21 0xf350a2414230a20041f021b040e190f013d022204]⟩,⟨2,0x2034f22b80c89bb7300200,0x1110011002111,[.raw 2 0x15f5fd5 6 0x13a02013702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11680.length) := [(0x5cb498ae712e5e1b96886,0,41),(0x4653d674002dfadf5ce58,11,42),(0xbf7571b9c70b419afc60c,13,40),(0x1e21a21ba0b494011f0328,13,57),(0xb0869d5d59ffc2b54734c6,13,59),(0x4550752e5bc895bfecbb90,14,29),(0xb71963d9f1288072cfb794,14,49),(0xe382baf7c869988c5d7a8,15,32),(0x6f06579cb9d36ae1de83e6,15,56),(0x7b7c582dd74e76e5dae7b0,15,59),(0x58500484d2fdba11e7a5a4,16,31),(0x48dc867e6bdb5c6a64608a,16,59),(0x10b793be75eb975437a23ca,17,50),(0x335be1f663572d967c65ba,17,53),(0x29d1ecf0e52573d8cf07d0,18,33),(0x1ab5bb3e01dd88f3dd2884,18,50),(0x7677bede33a70cae2564a,19,59),(0x2bfecdc4a91dfbf45eb450,20,35),(0x1691be8846f6e93060c8720,20,36),(0xa8f10a7784adf5783bada0,22,35),(0x477af74ab8250491e5b89e,22,56),(0x961d298358d61752c4e2c8,24,24),(0x9526a389722c199681dd8c,24,53),(0x3ac85a46b10ff9725573c0,25,26),(0x21b8d87f69f137742ea9b66,25,51),(0xb4d570c3ea7fcdbac22bce,26,53),(0x75c93b5ff724b8f3d78c94,26,56),(0x118b96792740f72e39fcc6,27,49),(0x37a97a0d907f4975ba0dec,29,32),(0x8d682ee7ecc94d1baeff8a,29,52),(0xad267854547cd8b823ed46,29,54),(0x304ce9c1253787cf3ad10e,29,60),(0xd4b5714c11b30d59d37c,30,53),(0xc1e636137374aecd289b4,31,31),(0x17cb51d150ac8b7fb5132,31,38),(0x6624bf0c7b22550de7f92,31,39),(0x7ec33173102f63f894ef0,31,40),(0xeb63a3e63c9f481e5c392,31,42),(0xc65534d5ff34f6f5b21f1e,31,53),(0x900d9188e076d50a2f4b00,32,32),(0xbdfe77200937d6344a5b6,32,40),(0x307a92a5c2d1601eb506da,33,50),(0x1bf29e843c604ba1996bafe,33,59),(0xcfcf82d6e79756687e4f0,35,38),(0x5daf7221f44fa699ed72d4,35,39),(0x3442451a039dd78429de2,35,41),(0x620307cff0eea74396b16,35,42),(0x2dce9e893ce9b578402fe,36,39),(0x3bd82914ca560bc07ee9f4,38,53),(0x17cf27b21f8b43ceade094,38,54),(0x5f468a7e97413de8105d8,38,59),(0x1a567948f666c73b722837,39,45),(0xa16109faf8afb93754f10,39,47),(0x34c746b2b13132188db04,40,49),(0x851aa1040d182b705f117,40,52),(0x1141e4be9c59a59f8c69b,40,54),(0x487d2b8e6be3b43487a0c,40,57),(0x1240217d8b65a4bec6d2da,40,61),(0x441bf7696cf6c9868f015,41,52),(0x77683d53e61344a6d3aef,41,54),(0x5d64cac280bc5ff1a3db7,41,57),(0x826a124ede401c4dcd2af,41,59),(0x100097533ea61cd5d6f64c,41,61),(0x36e005f56db08e8e4950,42,52),(0xd9deb34ecc7ff5f84ee53,42,56),(0x24ab2186cda222a0315344,49,49)]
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
theorem conclusion : AffineWireTree.Solves t11680 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11680

namespace W113Vega13.C00.N11681
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11681
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11681.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0x308090fa855415237b4,0x110201000111,[.raw 2 0x35fdfd5 21 0x12d02000405370535021f02190218020f020d0a0f]⟩,⟨2,0x4fc2c3445b3fc37054e,0x110101000120,[.raw 2 0x35ddfdf 31 0x12d02053b2d37322c1e2414230621041f141a1c1902120210080f5a0b641b]⟩,⟨2,0x22b8c1e042643d5e270,0x1001210111100,[.raw 2 0x1f7755f 24 0x12a01290128012701261421141a461801af110134022404]⟩,⟨2,0x2d900691a9a4692b70c,0x120100111100,[.raw 2 0x37df55f 8 0x13d020404012b02]⟩,⟨2,0x66da6ae7d7cf2766870,0x110201000011,[.raw 2 0x35fdff5 24 0x134022404012a01290128012701261421141a461801af11]⟩,⟨2,0x244c7b4330630275458,0x1001210111000,[.raw 2 0x1f7757f 21 0x5370535021f02190218020f020d0a0f012d020004]⟩,⟨2,0x7020616d11316cfd800,0x1002100111100,[.raw 2 0x1fdf55f 23 0x53d053b05390f330421021a0818021604111e13013002]⟩,⟨2,0x2ef86701060bc5f3a78,0x112001000011,[.raw 2 0x35fdff5 22 0x13402012a01290128012701261421141a461801af11]⟩,⟨2,0x7df25a7edc51369b98,0x1002100111000,[.raw 2 0x1fdf57f 8 0x12e020130020204]⟩,⟨2,0x7c3396972946ae6ad0,0x1001200111000,[.raw 2 0x1f7f57f 10 0x12e0201300224020206]⟩,⟨2,0x1b819ec6e09bdd7a4c,0x1001010111201,[.raw 2 0x1f7757d 6 0x13802012d02]⟩,⟨2,0x17316a5196bafe7b9e0,0x1001010111021,[.raw 2 0x1f7757d 31 0x53b2d37322c1e2414230621041f141a1c1902120210080f5a0b641b012d02]⟩,⟨2,0x6ca4e1417a24b68d610,0x1021011000011,[.raw 2 0x1f75ff5 8 0x12b02013d020404]⟩,⟨2,0x6d566a9aa505ab4c904,0x1001011210011,[.raw 2 0x1f75df5 22 0x12a01290128012701261421141a461901af11013d02]⟩,⟨2,0x711fed4ceee0204a71c,0x110100201100,[.raw 2 0x35dff5f 22 0x13d02012a01290128012701261421141a461901af11]⟩,⟨2,0x2e7eba4a33f3f71cea,0x120100101100,[.raw 2 0x37df75f 25 0x13d0205381e36052f052c012602200a1a02190218100d2815]⟩,⟨2,0x97c5bbdf9b1bf1da06,0x1110011002111,[.raw 2 0x15f5fd5 6 0x13a02013702]⟩,⟨2,0x744393243f10e389b0,0x1102100111000,[.raw 2 0x17df57f 14 0x13a013701320601380130012f06]⟩,⟨2,0x729ba8648fb450a442,0x1101010111102,[.raw 2 0x177755f 8 0x138020b04013602]⟩,⟨2,0x554065ff7b6d23e36,0x1101200111000,[.raw 2 0x177f57f 14 0x13a013701320601360207020206]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11681.length) := [(0x3dc3b83d0b433a02902,2,42),(0x8a5c0eded9b07ce490,11,41),(0x73fdece25a3a4029e2,13,40),(0xb0ae938d1be649f3176,13,52),(0xc3779ad9df0c7fbe1b6,13,59),(0x180d0573343fc6d8fe,14,44),(0x4634e81436fd2917000,14,49),(0x3df2966330cfc6bca2,14,50),(0x3445b147052ce126b6c,14,51),(0x4c1ab6b5ce787ec68b6,14,52),(0x39e859e59740afd4286,14,53),(0x88fe8813b01845d3348,14,55),(0x22feaff2e18d9eca270,15,15),(0xbaa74ffd5c33c9572c,15,32),(0x15cc9133f58467170240,15,35),(0xe7bc77c52abf41dfea,15,49),(0x55c40ac495d3194f216,15,56),(0x2ae80f6d75d51779800,16,31),(0x3528d0e6b0177b351b2,16,56),(0x28e121f5d6860ceae4,17,24),(0xa9d06fb14c6b1ad90cc,17,25),(0x4640fa9a0e1d2cca76,17,47),(0x338874bd080cfae1288,18,25),(0x9962abbdc09804af538,18,33),(0x868e3e90a9dc4d320c,19,60),(0xd4749ba0e408d876c28,24,24),(0xd65d918324e09daf262,24,53),(0xd542f7a9dddbe7a7e30,24,59),(0xb937f37720b9fa55344,25,25),(0x910e0838d1ef0b57484,25,26),(0xbcd2697069ee2948720,25,31),(0x3c885f6c3201f7b6718,25,33),(0xe3498363424df60c8f6,25,53),(0x120153d50fa12a802b38,25,55),(0x22d630f533ce82857fe8,25,57),(0x17f20e02ae0ca6c758,26,31),(0x1e5040192d982f4c380,26,36),(0xc30b2d285f313ab51b4,26,58),(0x107e2470747580cb1118,26,59),(0xfada547e042a8914b08,28,36),(0x1d0f346e60787a72124,30,35),(0x304c24f49a1c18b4cbc,31,34),(0x28242b3d1aaaf9920,31,42),(0x2261ebb01d60af745d4,31,45),(0x752fe9348eb510c8dea,31,47),(0x2542370da8b00fbd182,31,50),(0x9bd96d754a4779ddc76,31,61),(0x82eb425fa1696667c24,32,33),(0x1cc8cac6f909f8294dd0,32,55),(0xa9f9e5ef3a8c4754d26,32,61),(0x55bf0b9908987e86050,33,36),(0xc0afc18e675b2342ed6,33,54),(0xc983649201feeac6c4e,33,59),(0x40c972dff0c61ed4e22,33,60),(0x25d554fc4fdbd6c8ca,35,38),(0x16d470472d6a55fc90b,38,53),(0x18878bb1987bef35517,38,55),(0x5c2c700c49d96a6e7c,38,59),(0xbb24b770ccdbd1e204,39,59),(0xdbf7f509e93207eb50,40,49),(0x1380c8f8a6ac0eb2154,40,56),(0x66e206575f9833d8f,40,57),(0x4b69daa81f149b2c95,41,56),(0x780dbb3c3eb8e386da,42,47),(0x94c195915268916f12,42,49),(0x16c5cbec1d1332cce1,42,56),(0x46459b727baa1eab792,44,59),(0x3f48eb9ce55046a7639,46,59),(0xa831ce34d453607e8f,47,47),(0x5b4bd53916348abb4b0,54,57),(0x830e90a6522ded35657,59,59)]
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
theorem conclusion : AffineWireTree.Solves t11681 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11681

namespace W113Vega13.C00.N11682
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11682
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11682.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0xa62c97152,0x110201000111,[.raw 2 0x35fdfd5 21 0x12d02000405370535021f02190218020f020d0a0f]⟩,⟨2,0xe925161a,0x12011000111,[.raw 2 0x3df5fd5 31 0x1e3b28392d380a31232f0a230620101f061a0215100e040d5019012e020b04]⟩,⟨2,0x186b6395e,0x112011000111,[.raw 2 0x35f5fd5 17 0x53b05340220021f021a040e0a0d012e02]⟩,⟨2,0xc8e8c4b60,0x112011000011,[.raw 2 0x35f5ff5 19 0x130020535053302210220021a0218020e0a0f]⟩,⟨2,0x6788ca414,0x110101000120,[.raw 2 0x35ddfdf 31 0x12d0223372d2c1e2414230621021f121a181902120210060f500b0a035a1b]⟩,⟨2,0x473888d2a,0x1001210111000,[.raw 2 0x1f7757f 21 0x5370535021f02190218020f020d0a0f012d020004]⟩,⟨2,0x5e97711f4,0x1002110111100,[.raw 2 0x1fd755f 22 0x12a01290128012701261421141a461801af11013402]⟩,⟨2,0x9f26e7490,0x1001210111100,[.raw 2 0x1f7755f 24 0x12a01290128012701261421141a461801af110136020b04]⟩,⟨2,0x144c07ac4,0x110211000111,[.raw 2 0x35f5fd5 23 0x3c3b052d012a78243c231621181f240e0a007813012e02]⟩,⟨2,0x3f253cb4e,0x110201000011,[.raw 2 0x35fdff5 24 0x136020b04012a01290128012701261421141a461801af11]⟩,⟨2,0x12120794b8,0x120110111100,[.raw 2 0x37d755f 19 0x53b05340220021f021a040f0a0d0139020c04]⟩,⟨2,0x6bd140856,0x1001010111201,[.raw 2 0x1f7757d 6 0x13802012d02]⟩,⟨2,0x81fa2f3d8,0x1021001000011,[.raw 2 0x1f7dff5 19 0x139020c04053b05340220021f021a040f0a0d]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11682.length) := [(0x6a59ee57de8,7,35),(0x347f5869b2,7,49),(0x91b72dd04,11,17),(0x9a49f8d3b8,11,33),(0x458be2d26a,11,51),(0x165f43e34,12,25),(0x1002cb2884,13,25),(0x173f4c5760,13,32),(0x16178a360,13,33),(0x11b2232f08,13,55),(0xf26d6a0f8,13,57),(0x8479c9920,14,14),(0x3741f8214,14,31),(0xa13987854,14,36),(0x32fdc6ebe,14,54),(0x7b36b36f4,15,31),(0x2ca46b1c20,15,35),(0xbb5809a9c,15,36),(0x13cab69404,16,56),(0x1f2c9aa448,22,36),(0x2ec075aa78,24,24),(0x15a724ee12,24,49),(0xb2e552ff6,24,58),(0x204eced1a8,25,33),(0x554299df58,25,35),(0xe82185bb0,25,46),(0x14ca82fe5e,25,51),(0x647ce98fd2,25,53),(0x133ff3341c,25,56),(0x4192063e9c,26,35),(0xab79e6314,26,36),(0xb4cab3fae,26,45),(0x48db96e82,26,47),(0x240c3b37e4,31,35),(0x4e499291d0,31,36),(0x438f4c2c1e,31,47),(0x1808e96590,31,54),(0x351ddb368c,31,56),(0x130185dd6a,31,59),(0x58d15295fc,32,35),(0x85cbe3a50c,32,36),(0x2e7e98aec0,32,53),(0x91b72dd04,32,54),(0x62bc6d9da8,32,55),(0x5db33fa46,32,58),(0x12fc28014c,33,33),(0x82028038a4,33,35),(0x68f24e3bc0,33,36),(0x1320bfec02,33,50),(0x8ce7d10668,35,35),(0x282996d76ee,35,45),(0x162cb909eec,35,56),(0x5b69abdba4,35,59),(0xae2a7f03b8,36,47),(0x29e54e205,38,58),(0x56f4a6fe,40,56),(0x15ae86fc4,44,49),(0x330b2c96f4,44,58),(0x53a5099d7e,45,45),(0x25e118926c,45,47),(0x77bb5f0cd9,45,53),(0x1714207ebd,47,53),(0x26931145e,48,56),(0xa667cf482,49,49),(0x659df7e0b5,49,54),(0x6b44098fd,49,56),(0x3e03fa7f71,49,58),(0x44c4b0b527,53,56),(0x8cd9f8e2e5,54,56),(0x1b28383761,54,59),(0x69a1a4d5a2,55,58),(0x3b36eeb67,56,58),(0x2ef714de50,57,59),(0x3e6849ad44,58,58),(0x213ce313ba,59,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 62
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t11682 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11682

namespace W113Vega13.C00.N11683
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11683
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11683.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x42b54ec151c45c9144,0x1001010110021,[.raw 2 0x1f775fd 25 0xa3a052c14240a23041a0219020e020d0a0b0f13012d020304]⟩,⟨2,0x14d4b2acea264b4d90,0x112011000011,[.raw 2 0x35f5ff5 19 0x130020535053302210220021a0218020e0a0f]⟩,⟨2,0x5c879942bea270820,0x110201000111,[.raw 2 0x35fdfd5 21 0x12d02000405370535021f02190218020f020d0a0f]⟩,⟨2,0x86b06d35119f5ef80,0x1012011000111,[.raw 2 0x1df5fd5 21 0x538052f0a2b022102180215040e140f0137020b04]⟩,⟨2,0x330ed5c1e8d7cdc0,0x1112011000111,[.raw 2 0x15f5fd5 22 0x12a01290128012701261421141a460e01af11013702]⟩,⟨2,0x17efb403c0de61976c,0x1001210111100,[.raw 2 0x1f7755f 24 0x12a01290128012701261421141a461801af110136020b04]⟩,⟨2,0x16d7970795d8c7667c,0x1002100111100,[.raw 2 0x1fdf55f 19 0x535053302210220021a0218020e0a0f013002]⟩,⟨2,0x1e56168f1f9f0aed20,0x110101001120,[.raw 2 0x35ddf5f 25 0x12d0203040a3a052c14240a23041a0219020e020d0a0b0f13]⟩,⟨2,0x10887e297cc797a96c,0x2100111100,[.raw 2 0x3fdf55f 36 0x1380137012d060a36373528340531052c02280a23141f141912102c0e2a0d1e0b01d71b]⟩,⟨2,0x10be77b5162e0ab21c,0x1112011000011,[.raw 2 0x15f5ff5 36 0xa36373528340531052c02280a23141f141912102c0e2a0d1e0b01d71b01380137012d06]⟩,⟨2,0xb9474025a9da5db34,0x2100111000,[.raw 2 0x3fdf57f 22 0x13702012a01290128012701261421141a460e01af11]⟩,⟨2,0x338adb74e9b59b28c0,0x110101201100,[.raw 2 0x35ddf5f 38 0x53a4135012a0a24462332201a1f100e7d110a3a052c14240a23041a0219020e020d0a0b0f13]⟩,⟨2,0x203db6cec32f7ae59c,0x112001000011,[.raw 2 0x35fdff5 22 0x13402012a01290128012701261421141a461801af11]⟩,⟨2,0xb0540c2dfef12f114,0x1021001000011,[.raw 2 0x1f7dff5 19 0x139020c04053a05300220021f021a040f0a0d]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11683.length) := [(0x4a1bf56fd2b4dd84,6,40),(0x42a1aabed653d09f18,11,17),(0x114a87849360806988,12,17),(0x9e8855bb742028f240,12,33),(0x18f245d2506bca64c4,13,13),(0x1d0731dd75c9e9e40,13,14),(0x1ebe9d32cfa5f403b8,13,18),(0xaa2b8cf932512cfabc,13,35),(0x16f5d7085f46aa618,13,40),(0x63d991edb540fda388,13,54),(0x2f4b57e36b05c175ac,13,57),(0x1d146d2934ba4333dc,14,14),(0x2909b300a2ccf1928,14,15),(0xf5b7720fad6cc140c8,14,35),(0x8fe119a88d702fb8,14,40),(0x33d23dc6cb04fd3c28,14,49),(0x1c20b5633c2dc8a708,15,31),(0x9437eadfa569bb08,15,32),(0x1570d8919e1fd8069ec,15,35),(0x3f63390665e9cc278,15,56),(0x138bfaef39f5cf2da4,16,47),(0x15cd6e59e08b1df1c0,17,36),(0xa03775d5dbc8c08b0,17,45),(0x8c64cc12a57e55df4,17,50),(0x36f8bcc1342ce3df38,17,53),(0xab11400e441d34b40,18,33),(0x9888391dc394324f4,22,56),(0x283a7c53741146ee4,23,56),(0x1631ff439b64b6cae4,24,24),(0x29631aabf5b8e9268,24,26),(0x567e27c613cee210cc,24,35),(0x66d6ff60d270679874,24,47),(0x82fab1f268f8c73778,24,53),(0xa3a355d4be9730eb08,24,56),(0x162d6b4c77bb46e495c,25,35),(0x177b013c1c2beccacc,25,50),(0x7e32c135d7e4a7dfa0,25,51),(0x2ab9e86940bb17767c,25,53),(0x2b06fc2b5621bbf870,25,54),(0xc97501946795680fd4,25,58),(0x18f24777e6a20519d4,26,26),(0xc5234b8af65bad3c28,26,36),(0x38ede18fd580bd0770,26,56),(0x434cfd08b0d0e58118,27,36),(0x14053ab2708d8548c4,28,36),(0x169be1a2437a301c24,31,31),(0xb6c3702db1cc672a0,31,32),(0x6cfccdc5c33f717b40,31,35),(0x4e3c2d78201d28ec,31,38),(0x16c0a02d61dfc3630c,31,47),(0x563fd3869fdc1a6230,31,53),(0x5dba30a4c11d182e20,31,54),(0x1c531734f594ec7044,31,58),(0x1cd66743f8e7f8ee6c,32,32),(0x4df4806b5392e416c,32,40),(0x1cad55192b3070e0,32,42),(0xb17f7b890f30ca74dc,32,52),(0x51b1b0edad3d3d98ac,32,53),(0x3da31d0fcf779cdb24,32,54),(0x3359e1e979ffb8f5e8,32,58),(0x9166ff9200ad833c8,33,33),(0x274dcc854f7ac03984,33,36),(0x27c171c484271e00e4,33,50),(0xea3129b49b02438978,35,49),(0x24ab0a3b182b356cba,36,38),(0x294f09c40855160e6,36,39),(0x7b53f88ed49d9533a,36,41),(0x267cba343d07fc3a2,36,42),(0x6e23c4406bebd3642,40,49),(0xfae79efaf84988388,41,56),(0x3ec197c8875205a0c,42,47),(0x6ad81ac2d00dd34de,42,49),(0x7ca0637a3e13bc8cb,45,45),(0x6d26c5a9e9b6057c53,49,49),(0x4e0e8eb735239b0e1a,49,53)]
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
theorem conclusion : AffineWireTree.Solves t11683 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11683

namespace W113Vega13.C00.N11688
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11688
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11688.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x33681324a242564,0x112011000011,[.raw 2 0x35f5ff5 19 0x130020535053302210220021a0218020e0a0f]⟩,⟨2,0x174a370a3110334,0x1001210111100,[.raw 2 0x1f7755f 24 0x12a01290128012701261421141a461801af110138020004]⟩,⟨2,0xd8829ff1c12ceaa,0x1001210111000,[.raw 2 0x1f7757f 28 0x643a193919387d37192c042901280a193c18280f029315012d020004]⟩,⟨2,0xe06df8e35d0c17a,0x112011000111,[.raw 2 0x35f5fd5 8 0x130020204012e02]⟩,⟨2,0xa1664801320269e,0x211001000011,[.raw 2 0x3d7dff5 6 0x13402013902]⟩,⟨2,0x201df9fde9ef7c14,0x112001000011,[.raw 2 0x35fdff5 22 0x13402012a01290128012701261421141a461801af11]⟩,⟨2,0x627ba8531032af4,0x1001010111020,[.raw 2 0x1f7757f 21 0x53b053a05380537041a0219040f0a0f012d020004]⟩,⟨2,0x3ad5500019063be,0x1001010111120,[.raw 2 0x1f7755f 29 0xf3b053a05393738052f02260220341a02190418040f4b170138020004]⟩,⟨2,0x2b9b66108e25502,0x110101000121,[.raw 2 0x35ddfdd 21 0x12d020004053b053a05380537041a0219040f0a0f]⟩,⟨2,0x6de078ec098821e,0x112001000010,[.raw 2 0x35fdff7 17 0x13b02012a01280a210a1a181846003c0d]⟩,⟨2,0xf437eb4c408f0d4,0x1002100111100,[.raw 2 0x1fdf55f 19 0x535053302210220021a0218020e0a0f013002]⟩,⟨2,0x13b7cd7c45e03836,0x110101000020,[.raw 2 0x35ddfff 20 0x13802012a012901280127012614215a1a01af0f]⟩,⟨2,0x10d67f37b6a75482,0x1101011010021,[.raw 2 0x1775dfd 29 0x13c020f370a351e2f052c1e231e220621041f021a02160410020f2819]⟩,⟨2,0x174a9ddd382504a,0x1200110111100,[.raw 2 0x1fd755f 6 0x13902013402]⟩,⟨2,0x3dbd78089fcec74,0x110211001010,[.raw 2 0x35f5f77 38 0x1e13a02983801aa37018c3101283c231621661f0a1e0a1a22197c0f03a41901330202020006]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11688.length) := [(0x537b3ca988fde4,0,41),(0x6ddfb959d74925c,2,42),(0xa44f792414f8b150,12,33),(0x1816473ffa0dad60,13,13),(0x298322edffb10bc,13,32),(0x47c0ef4bbaf93320,13,35),(0x140b197c74443c1c,14,26),(0x1c3b4f90bc29966,14,48),(0x1d8086033a9943ee,14,49),(0xae70dee75980f78,15,15),(0x1b4d5ed05faa06c,15,32),(0x19fd71f0be876544,15,35),(0x48bebcef3d90536c,15,58),(0x549bb3d052d990,16,31),(0xe1d5d8886753932,16,57),(0x2280726b2f6ea8ac,17,47),(0xdf0085e895bcbae,17,55),(0x4d5caf9f6c3778e,17,60),(0x1584a9925a261c60,18,32),(0x23dd925f49b5dfc,18,33),(0x194b9d8c2900714,18,55),(0x11a3305b3dbc840a,18,60),(0x3429222236c4d9d4,20,54),(0x706264a3de14feb0,22,35),(0x2981e33b351c7452,22,57),(0x1992cba2ff18262,22,58),(0x577fddc54b8ac3a,22,60),(0x18b286b94a29d70,23,24),(0xa9598d6249d5eee,23,51),(0xa7e9f86d02f7752,23,55),(0x119c1f3b9280b39a,23,58),(0x42095a7359f7cdd4,24,24),(0x2d9109d9e8ce2aa4,24,54),(0x1234f6a498cf1596,24,58),(0x151785a51626f624,25,26),(0xdf213992f1dd4c0,25,33),(0x10028f30f5eb9a2,25,44),(0x356801ab14269ae,25,52),(0x391ad88ae1ec48fa,25,53),(0x1be7762d3d8ff71c,25,55),(0xdc39d56fe9e3ff4,25,58),(0x1584a9925a261c60,26,32),(0x416fc87952b0cecc,26,35),(0xa254b970ead4fd8,26,54),(0x6172a9325cafa986,26,58),(0x11e35d0994eb45d4,27,35),(0x31ff75ad12eea6fe,27,54),(0x67fd80990412dbc,27,59),(0x18f6f7ad463e0832,28,60),(0x20e5235103a27c36,29,54),(0xf045966d5c00d20,29,60),(0x7b7af0113f9d8e8,31,31),(0xa69d7780085ec24,31,34),(0x2dab1a7bb746f804,31,35),(0x2d5577e0112873b4,31,56),(0x10d37ce668cdeeec,32,33),(0x365f9d06549b0306,32,50),(0x6d1f065488a4000,32,55),(0xf3a040c9eadc974,33,33),(0x8cfc8af676e83e70,33,35),(0xa388e644055e874,33,57),(0x6af6d301ab690d2,33,58),(0x142b473d4152e6c6,35,38),(0x54e9638bf42f79a,35,39),(0x10c3f2ee87f485fa,35,41),(0x61aaab408f53e85,38,54),(0x3888347f3d9d842,38,58),(0xf1e09b8af248ef,39,47),(0x140b98952742902,39,54),(0x6cff32a5de2cbf6,40,54),(0xdcd4e4e2cafebe,40,58),(0x111c871c42fd617e,44,54),(0xb9b9a7c104a164,44,58),(0x45ee8b9e912fe6ef,46,58),(0x8191df46683ca95,46,60),(0x189d16962b306c53,49,59),(0xa0b624bed9cb1623,51,60)]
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
theorem conclusion : AffineWireTree.Solves t11688 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11688

namespace W113Vega13.C00.N11689
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11689
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11689.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 23 → CachedRows.Data := ![⟨2,0x1b45de804215b98de2,0x1002100111100,[.raw 2 0x1fdf55f 21 0x53c0533052e0221021a02180211020e0f11013002]⟩,⟨2,0x414cdd99ad6a8f79c,0x1001011210011,[.raw 2 0x1f75df5 24 0x12a01290128012701261421141a461901af11013c020b04]⟩,⟨2,0x8e53e149719f9295c,0x112011000111,[.raw 2 0x35f5fd5 8 0x130020204012e02]⟩,⟨2,0x6f465fec06b46ad64,0x110201000111,[.raw 2 0x35fdfd5 28 0x12d020004643a193919387d37192c042901280a193c18280f029315]⟩,⟨2,0x4634ceb21e78e28d4,0x110101000120,[.raw 2 0x35ddfdf 29 0x12d020f3a0f3919380f370f2c01280a2328220621181a0819040d4619]⟩,⟨2,0x5259f4dce5eb4a091a,0x20100111100,[.raw 2 0x3fdf55f 30 0x13c0204044b3a19364b3419321930012a04280a1928103c0e320d02de17]⟩,⟨2,0x99f766ef0533debf6,0x112001000011,[.raw 2 0x35fdff5 22 0x13402012a01290128012701261421141a461801af11]⟩,⟨2,0x27af16e02d82780a7e,0x112001000111,[.raw 2 0x35fdfd5 28 0x134020204643a193919387d37192c042901280a193c18280f029315]⟩,⟨2,0xb1976dde344af810,0x211001000010,[.raw 2 0x3d7dff7 8 0x13b020139020004]⟩,⟨2,0xac4fec561fad2d708,0x1001010111020,[.raw 2 0x1f7757f 21 0x53b053a05380537041a0219040f0a0f012d020004]⟩,⟨2,0x1e8be57083ca3078aa,0x1001210111000,[.raw 2 0x1f7757f 28 0x643a193919387d37192c042901280a193c18280f029315012d020004]⟩,⟨2,0x14e20cfc0d09df0a46,0x1001010111021,[.raw 2 0x1f7757d 29 0xf3a0f3919380f370f2c01280a2328220621181a0819040d4619012d02]⟩,⟨2,0x11bb3d722098fc5e2,0x1002100111101,[.raw 2 0x1fdf55d 21 0x53c05330221021a02180212020e0a000a11013102]⟩,⟨2,0x10675e49b1ba0cf87a,0x110201000010,[.raw 2 0x35fdff7 17 0x13802012a01280a210a1a181846003c0d]⟩,⟨2,0x4bc410adcf1b892438,0x110201000011,[.raw 2 0x35fdff5 24 0x138020004012a01290128012701261421141a461801af11]⟩,⟨2,0x16db49d082e38e1ce,0x1002100111000,[.raw 2 0x1fdf57f 8 0x12e020130020204]⟩,⟨2,0x1e1f408578c43ec96,0x11201000010,[.raw 2 0x3d7dff7 23 0x1e3b19371e36192f192b01270a1d0c1850110139020004]⟩,⟨2,0xc497b02d21b6bdcc0,0x1001011200010,[.raw 2 0x1f75ff7 29 0x53a143919351431142f1e23021f0e19040e2813013c020b0204020008]⟩,⟨2,0x1920a338198b20f6ea,0x1001011200011,[.raw 2 0x1f75ff5 23 0x53c0a3505320a23061f0a19040e140f013c020b020406]⟩,⟨2,0x39590d424f68e6c1c4,0x110100201100,[.raw 2 0x35dff5f 24 0x13c020b04012a01290128012701261421141a461901af11]⟩,⟨2,0xa0d3383adb5926f5a,0x1001010101021,[.raw 2 0x1f7777d 10 0x13a022204012d020404]⟩,⟨2,0x235ae114d413434e44,0x1021011000011,[.raw 2 0x1f75ff5 10 0x12b02013c020b020406]⟩,⟨2,0x1d89188f2cc7285168,0x1121011000011,[.raw 2 0x1775ff5 30 0x4b3a19364b3419321930012a04280a1928103c0e320d02de17013c020404]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11689.length) := [(0x12495252094650e510,0,40),(0x1645c91e0101903ddc,0,41),(0x29ca4d4acdd8d975d8,2,42),(0xa536a7f5e2c661dd2,13,44),(0xa8cd07158d20a59df4,13,58),(0x4214083ffbbd720724,14,14),(0x894385600d3f74d3e,14,50),(0x52d83c47488af9a3fe,14,52),(0x323c9b7ec3d32236b4,14,53),(0x3289e16d41dcc630a8,14,59),(0x1d372d345de6d1d494,15,15),(0xa60b546669ca98cdc,15,26),(0x3b7c62ee48a20783cc,15,44),(0x8e53e149719f9295c,17,17),(0xbf6bc6bc528a773e0,17,25),(0x132ab82c3e7ef01421,17,58),(0x20a99cf59ae4798808,18,25),(0x1fd243c8ff8a8e09b4,18,33),(0x13167a4e00c2763aae,19,47),(0x44d3b5d0f4a3765877,19,58),(0x7089144d2fa61081a1,20,58),(0x2e9d42dea1f1f186c,21,35),(0xcc7d6eb42963deaef,21,58),(0x326a0e578fe78acb8,22,57),(0x3257e12b6adf3d53c5,23,58),(0x43c545bb6fa3b627dc,24,24),(0x2e6a6f9d6d47f88648,25,25),(0xcfdf06b94489b4bb8,25,26),(0x7b3f291272c41d0b0a,25,47),(0x3e3137a39ba72fc064,25,53),(0x1501950101a56583690,25,55),(0x2485e9be9c9a149c16,25,58),(0x20b8b74780a5c3d5f4,25,60),(0x8e53e149719f9295c,26,32),(0x106bdcf0fba422f3870,26,35),(0xb3f5f9b1409d16c550,26,36),(0x2dd592421da9aab614,26,54),(0x254b6c2cca3cbcf993,26,58),(0xa96e22ceac8fd87ee,27,50),(0xa96e22ceac8fd87ee,27,52),(0x33d925ce05e33919b4,27,54),(0x11dffbd782402dbbc6,27,56),(0x13d1ffb141a4c08574,28,54),(0x46bf19e0c8c73fa422,28,57),(0x2834150dbdba6e03c4,29,54),(0x2c960f3c1e47c3a6c2,29,56),(0x8cee19b6a73e15c6d4,30,35),(0x1367e767e82487ee8,30,47),(0x111da17b8e2e2c76a0,30,54),(0x28091b1b4e0977018,31,42),(0xba639068ef7f15f78,31,53),(0x6b2d9186b8db8f4a68,31,60),(0x670946eb1c1718d168,32,35),(0x90a4d4a70a8cf7f4fc,32,55),(0x2b039199c0486c44ec,32,60),(0x4478b5a618d83790d8,33,33),(0x181af76fe447e9259f4,33,35),(0x87574cb9e3d71e952e,33,56),(0x29b9956e6ebec4090,33,58),(0x16cd5e532aef4c687e,38,55),(0x890e46b2a876181e6,38,60),(0x58821b874907d0660,39,47),(0xa18fd39bf55cc8125,39,57),(0x434274176238ac312,40,55),(0x9e3c7c953f887f9,42,52),(0xa5fc322821b4670d8,42,59),(0x43fd72db73defce568,47,55),(0xc42fa77a3f4d96abc,47,59),(0xcd9d9d5ae3c6c3ec8c,58,58)]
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
theorem conclusion : AffineWireTree.Solves t11689 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11689

namespace W113Vega13.C00.N11690
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11690
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11690.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x7800d643c9bfb4,0x1002110111100,[.raw 2 0x1fd755f 22 0x12a01290128012701261421141a461801af11013402]⟩,⟨2,0x2bc3322f05c58e,0x112011000011,[.raw 2 0x35f5ff5 19 0x130020535053302210220021a0218020e0a0f]⟩,⟨2,0x584d514a6ccb4,0x1002100111100,[.raw 2 0x1fdf55f 19 0x535053302210220021a0218020e0a0f013002]⟩,⟨2,0xa14774ddd3844,0x112011000111,[.raw 2 0x35f5fd5 8 0x130020204012e02]⟩,⟨2,0x1f14cfa4f7a872,0x1001210111100,[.raw 2 0x1f7755f 24 0x12a01290128012701261421141a461801af110136020b04]⟩,⟨2,0x292b1606cf8aaa,0x1001210111000,[.raw 2 0x1f7757f 28 0x643a193919387d37192c042901280a193c18280f029315012d020004]⟩,⟨2,0x270d6c27459bfc,0x110201000111,[.raw 2 0x35fdfd5 28 0x12d020004643a193919387d37192c042901280a193c18280f029315]⟩,⟨2,0x125e889e465dcc,0x110101000120,[.raw 2 0x35ddfdf 29 0x12d02053a0f3919380f37192c01280a2314220621181a0c19140b4619]⟩,⟨2,0x301441933d50,0x1001210111001,[.raw 2 0x1f7757d 28 0x4b3b0f3a32372332232c01290228041f0a1b0e1a0817019117012d02]⟩,⟨2,0x13dcf241115f82,0x1001010111121,[.raw 2 0x1f7755d 20 0x12a012901280127012614215a1a01af0f013802]⟩,⟨2,0x723a3623333e50,0x112001000011,[.raw 2 0x35fdff5 22 0x13402012a01290128012701261421141a461801af11]⟩,⟨2,0x9c1a5cab0821c,0x1001010111021,[.raw 2 0x1f7757d 29 0x53a0f3919380f37192c01280a2314220621181a0c19140b4619012d02]⟩,⟨2,0xf3019caa96df4,0x110201000011,[.raw 2 0x35fdff5 24 0x136020b04012a01290128012701261421141a461801af11]⟩,⟨2,0x2236569d126a9e,0x1001010101021,[.raw 2 0x1f7777d 10 0x13a022204012d020404]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11690.length) := [(0x19a536517622558,2,25),(0xae827fe5b6ac88,2,56),(0xe1e78785cb940,4,18),(0x4c988088296ae16,4,51),(0x4de37c12a1c65b4,4,53),(0x7f4be648679c90,13,13),(0x99e06db43921f4,13,33),(0x5448e23268892b4,13,35),(0x290106abc505c2,13,54),(0x5048296c4d5c00,13,58),(0x3d6ca2f585d40,14,31),(0x1af52c1894853c,14,47),(0xd401a32aed8eee,14,56),(0x846c0b0ace044,14,57),(0x1c539d3386b8c0,15,32),(0x1a63aff134d7d54,15,58),(0x58065eda93818,17,25),(0x3ff4219ac848cc,17,47),(0x967722e0892cb6,17,57),(0x14ba58fadff5c9c,21,35),(0x5f871daaddd35e,21,59),(0xc5777b3c1d08a4,22,35),(0x56830145c0e3ea,22,57),(0x6755abb79a9a5a,23,59),(0x545a8cd884f620,24,24),(0x13098cca0857ed8,24,47),(0x14d6191c61f1dfc,24,58),(0x1f31cbedeb838,25,26),(0x25ddab65e2de58,25,33),(0x27618a1cd2518e,25,47),(0xd38d847811ffea,25,51),(0x1acfc0b82dc690e,25,52),(0x12c5b9642fcbadc,25,53),(0xba294c2d7f3cbe,25,55),(0xb8d614b5cf9be0,25,58),(0xc545cb00173b40,26,35),(0xe4829e657f8c92,26,47),(0x1a93c8dfcb48040,26,57),(0xd39ebe8b06ac40,26,58),(0xa9429e3e1f0450,26,59),(0x13a52ae8355e82,27,47),(0x4e891a084587c,28,59),(0x21d966f5ba43334,30,35),(0xbcd4e75bc03bac,30,59),(0x726d3dc738f4c0,31,35),(0x75ab1f3fe5d024,31,47),(0x6d0951355ba6c4,31,56),(0x1e06bc1c25790a,31,57),(0x11d2c03940bdc2c,32,46),(0x2dff5edaadf1e0,32,51),(0x36e095cfa83190,32,55),(0xf5a1283a963828,32,56),(0xe67f9eac0ccd38,32,57),(0x1118e9096dd3a70,32,58),(0xff4c0352ba53a,32,59),(0x698f796c542924,33,33),(0x32f34445ed69f94,33,35),(0x7f75a64bbf8740,33,51),(0xe42b38e6a4662a,33,54),(0xe98309f04fe0fe,33,56),(0x139e467dbb520e,33,58),(0xe26c2265ded718,33,59),(0x1bb576e483c64c,35,38),(0xd2d4f60bdec9e,35,40),(0x36091821595c1,38,47),(0x162fb49ec89b83,38,59),(0x8682650b1600f,39,47),(0xe5c95872fed3,39,59),(0x6321b7fd448e5,40,49),(0x880d346c35a69,42,49),(0xaafb417a675400,49,49),(0xaafb417a675400,49,53),(0xbc88604ccce4f2,49,54),(0x1fe64d512457fd,51,58),(0x9eb5d5691c76ca,52,57),(0x40115c3aac2d4d,57,58),(0x22f19ccdc59150c,58,58)]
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
theorem conclusion : AffineWireTree.Solves t11690 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11690

namespace W113Vega13.C00.N11691
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11691
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11691.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0xd77f38b5,0x110211000111,[.raw 2 0x35f5fd5 17 0x53a0a24041f021b0219020e0f0d012e02]⟩,⟨2,0x4431abc94,0x1002100111100,[.raw 2 0x1fdf55f 19 0x535053302210220021a0218020e0a0f013002]⟩,⟨2,0x51fabea2f,0x1002110111100,[.raw 2 0x1fd755f 22 0x12a01290128012701261421141a461801af11013402]⟩,⟨2,0x87f90c312,0x110201000111,[.raw 2 0x35fdfd5 27 0x12d020004193919382d37192c01280a191c1808170810080d7315]⟩,⟨2,0x7672b1d8f,0x120100111100,[.raw 2 0x37df55f 8 0x13a020304012b02]⟩,⟨2,0x29f9e6b73,0x110211001111,[.raw 2 0x35f5f55 22 0x12a01290128012701261421461f141a01af11013302]⟩,⟨2,0x22f8ee1fb,0x110201000011,[.raw 2 0x35fdff5 24 0x138020004012a01290128012701261421141a461801af11]⟩,⟨2,0xeb0afcb5,0x1001010110121,[.raw 2 0x1f775dd 21 0xa3a05330a24021b0a1a0419040e190f0138020304]⟩,⟨2,0x517a9fa78,0x110101001020,[.raw 2 0x35ddf7f 21 0x1380203040a3a05330a24021b0a1a0419040e190f]⟩,⟨2,0x5969b57eb,0x1001210111000,[.raw 2 0x1f7757f 27 0x193919382d37192c01280a191c1808170810080d7315012d020004]⟩,⟨2,0xfafb0681,0x1001200110000,[.raw 2 0x1f7f5ff 22 0x13302012a01290128012701261421461f141a01af11]⟩,⟨2,0x96281a399,0x1021011000011,[.raw 2 0x1f75ff5 8 0x12b02013a020304]⟩,⟨2,0x7eca888b0,0x1001011200011,[.raw 2 0x1f75ff5 19 0x53a0f350a23061f0a19040e140d013a020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11691.length) := [(0x24f5802ec8,0,25),(0x45210e179c,0,35),(0x2cb0a3d7c,2,25),(0xa66d225268,2,35),(0x3ae643575d,2,45),(0x293fd0ccf4,2,47),(0x98c3f8866a,2,56),(0x1745d924fa,3,13),(0xdd36937ec,3,23),(0x20693ba987,3,44),(0x78fe312f46,6,53),(0x153ab755b7,6,54),(0x24cfbe8b3,7,40),(0x2f9a29e73e,7,58),(0xf639476a5,13,44),(0xcac8b24fb,13,52),(0x1859740902,13,57),(0x340f5bb6e,14,14),(0x11975141d8,14,26),(0x46bc29ad8,14,34),(0x6e9b49bf6,14,49),(0x1c4843a49,14,50),(0x10701d2c18,14,52),(0x1250bd9121,14,53),(0x237e48ef8,14,58),(0x2c0fd8d9f8,15,35),(0x63c4e6e5c,17,25),(0x499f7d166,18,33),(0x1117d2935c,24,24),(0x34ac21242a,24,35),(0xd74e5ced3,24,44),(0x1284a3c587,24,53),(0xa5b0388f5,24,57),(0x99d02a304,25,25),(0x4b835237a,25,33),(0xb7de36ef2,25,35),(0x722ed7b09,25,45),(0xb57d29c5b,25,47),(0x4a7d6e670d,25,52),(0xc0e647660,25,55),(0x5d047515e,26,31),(0x4fc031c468,26,35),(0xdd36937ec,26,47),(0x12b3dbecdf,26,54),(0x34d6fd8c6a,26,57),(0xcbf2a135e,31,31),(0x2b3bd6f3a6,31,35),(0x1a2889da,31,42),(0xb80eb8b7f,31,47),(0x9a36ddb1e,31,53),(0x5d2a8a949,31,54),(0xef1461b2b,31,58),(0x179532a800,32,35),(0x4bd90222c,32,36),(0x76c8b0696,32,50),(0xfbeeecb9f,32,52),(0x2576cd6f0e,32,55),(0xdd36937ec,32,56),(0x11221ed894,32,57),(0xf96c413e6,32,58),(0x7cbf9862a,33,33),(0xd4f1dd830,33,35),(0xcd660e351,33,53),(0x7a23d258a,33,54),(0xa5b0388f5,33,57),(0x45255e5c94,35,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 62
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t11691 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11691

namespace W113Vega13.C00.N11695
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11695
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11695.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x18a33d20f5af463bde,0x1002110111100,[.raw 2 0x1fd755f 22 0x12a01290128012701261421141a461801af11013402]⟩,⟨2,0xb9904da3344d8d759c,0x110101000120,[.raw 2 0x35ddfdf 27 0x12d020a3a23380a370a2c012814240a231a1a0419020d0a033217]⟩,⟨2,0x1ad61151490fd8106c,0x1002100111100,[.raw 2 0x1fdf55f 19 0x535053302210220021a0218020e0a0f013002]⟩,⟨2,0x4249c5cb16c31eb0bc,0x12011000011,[.raw 2 0x3df5ff5 27 0x139020704053a053705350532052d0221021a0211020f020e0f15]⟩,⟨2,0x2fcf9d8994b4e4f3c,0x1001210111100,[.raw 2 0x1f7755f 24 0x12a01290128012701261421141a461801af110138020004]⟩,⟨2,0x77fe5d9ecf1f9555bc,0x21011000011,[.raw 2 0x3f75ff5 19 0x139020704053505330a230421040f020e0a0d]⟩,⟨2,0x1b6e592c63d0fa464e,0x110101000020,[.raw 2 0x35ddfff 20 0x13802012a012901280127012614215a1a01af0f]⟩,⟨2,0xe8b278e6b0e0d6d88,0x1001210111101,[.raw 2 0x1f7755d 17 0x12a01280a210a1a181846003c0d013802]⟩,⟨2,0x8d0da5796dd2db00c,0x12001000011,[.raw 2 0x3dfdff5 29 0x13902373c01c33a55321e310127221f2c1d701822113810160d03a417]⟩,⟨2,0x1188216704595bbcc4,0x112001000011,[.raw 2 0x35fdff5 22 0x13402012a01290128012701261421141a461801af11]⟩,⟨2,0x4dc5808cc54527e770,0x100112111100,[.raw 2 0x37d755f 8 0x13c020139020c04]⟩,⟨2,0x921985a9931f82704,0x21001010011,[.raw 2 0x3f7ddf5 21 0x1390204040f350a241423041f021b0a0f040e190f]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11695.length) := [(0x55eaa28051a71692cd0,2,31),(0x9e97e31a621cdff8d8,3,13),(0xa8bfa2828a30c6e4e8,3,32),(0x1226bbf2ea01cc3b098,7,31),(0x1151996993e46d0a7e4,12,13),(0x37ba511f688a0cdaf0,12,32),(0xd130c7fe8502bdb80,13,13),(0x5ddec285c49f91fb58,13,18),(0xf3cc31aa70a4039b0,13,32),(0x423dccf4c141c51dc4,13,33),(0x1cdddfea5cefdea4b4c,13,35),(0x46cbb2d0725cc188b0,13,44),(0x985af62dfbb06725aa,13,56),(0xc21178bbdfda5c9ab4,14,34),(0x15ef15bfe42fe1a4590,14,36),(0x12623d9a57e9917782,14,48),(0xe23356ef2227763ba8,14,50),(0x24037f44a4c12d541e,14,54),(0x466c3dccbeebc206b6,14,55),(0x3c371ee6764300d4e4,14,56),(0x3163ecd4069f0c3d7c,15,31),(0x1875ced69c305f0950,15,33),(0x2dd5db4611e5e34428c,15,35),(0x2331fd8b50fbcafcdb0,15,36),(0x1e25403f93b7a4e49a,15,60),(0x60b4b11bb0c4293194,16,47),(0x67ac2518e21a3eb96e,16,59),(0xc6e27cdd3a494b39bc,16,60),(0xb678bd6ac60dbe2564,17,59),(0xe110b7fb4a1e80e4a,18,47),(0x15253b0b56fa1b8240,18,54),(0x7bcce9c00e527e2446,18,59),(0xc73422cf1afe2d710,19,59),(0x310e3fa557ae299440,22,35),(0x33969f46f70e24f544,24,58),(0x4c734fe2632ad6690c,25,32),(0xc224ed965171fcffd4,25,35),(0xc35d754b41660e9aa0,25,57),(0x503230798c7381eb52,25,58),(0x12735761006b361b28,26,26),(0xfa2f52378214aae80,26,31),(0x379f4a2abbca0102b70,26,35),(0x1e69ec1ff9b24da0ae,26,58),(0xe33017ef1abbd304,27,60),(0x2285f9bde74dc9279c,31,31),(0x1777dd0fc82ee3a8574,31,35),(0xb11adc58834c7e4660,31,58),(0x946d81282cc633f80,32,32),(0x28c9220ab2df0d00b0,32,33),(0x9e38e66e6d23a81454,32,35),(0x16a569f95e7e683c5c8,32,36),(0xe13a658e741afffb6a,32,54),(0x1a8d3598f8bc0bbff0,33,33),(0xe4425d79deb8280f88,33,35),(0x93300b03b587a34148,33,36),(0xdd83b383077bd1186e,33,54),(0x86d202883abb5141e8,34,47),(0x17fc9c8a6c9e8e36266,34,60),(0x134d33aedf08508dca,35,40),(0x162845e653fb8d8b78,35,44),(0x1b83130bd2b8074e44,36,38),(0x96d0eca831de32e60,40,57),(0xec86f94ca43ab498d,41,57),(0xa7b51c96f270ceb08,42,47),(0x1bce9c4e499b046c62a,47,50),(0x1a8c1ce3e2a26ecc9fd,47,53),(0x69c5338caf5ea2ccde,47,55),(0x1d707a299e2d54894b2,49,57),(0x18134ab8e2249ec4f30,51,59),(0xfd19fe811229b09e06,52,57),(0x24455842fc22d39a45b,52,60),(0x15b6be7f277da09175e,53,59),(0x1abe483f03732a4c305,54,54),(0x37d50d86cd9b1e1ed11,55,60),(0x62844e442da944f327,56,57),(0x16685e4ff7a00341b73,56,59),(0x6b8023bbd21af4488d,58,60)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x3e343076a8c25148,![32,11,37,-12,40,-19,-1,-9,-8,31,-35,5,9]),(0x402713fb2d47fac4,![29,-35,35,-38,-17,9,-32,37,11,10,18,-8,-40])]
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
theorem conclusion : AffineWireTree.Solves t11695 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11695

namespace W113Vega13.C00.N11697
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11697
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11697.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0xdf23685e,0x1002100111100,[.raw 2 0x1fdf55f 28 0x733c053b37353733052d022a2a212c202c1a5a182c1102cf17013002]⟩,⟨2,0x2cbee3598,0x112011000011,[.raw 2 0x35f5ff5 28 0x13002733c053b37353733052d022a2a212c202c1a5a182c1102cf17]⟩,⟨2,0x16139ecf2,0x21011000011,[.raw 2 0x3f75ff5 25 0x139020704143c053b02210620021a0213041102100c0f2313]⟩,⟨2,0x31f63ef0,0x121011000011,[.raw 2 0x3775ff5 21 0x13002053d053c053605330420021a0218020f0a11]⟩,⟨2,0xa465c1b5c,0x110101000120,[.raw 2 0x35ddfdf 27 0x12d020a3a23380a370a2c012814240a231a1a0419020d0a033217]⟩,⟨2,0x71e1daa94,0x112001000011,[.raw 2 0x35fdff5 22 0x13402012a01290128012701261421141a461801af11]⟩,⟨2,0x43fcf69c2,0x1002110111100,[.raw 2 0x1fd755f 22 0x12a01290128012701261421141a461801af11013402]⟩,⟨2,0x274bebbc0,0x21001000011,[.raw 2 0x3f7dff5 22 0x13902012a0129012802261421141a0a103c0f01af11]⟩,⟨2,0x2c5c642ec,0x1001210111100,[.raw 2 0x1f7755f 26 0x12a01290128012701261421141a461801af11013a0138013606]⟩,⟨2,0x2c15ef6d4,0x20101111100,[.raw 2 0x3fdd55f 21 0x536052b0620021a02180a0b013c013a0138020708]⟩,⟨2,0x169dbdbda,0x120101111100,[.raw 2 0x37dd55f 24 0x12a012901280127012614214620141a01af11013c020704]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11697.length) := [(0x1bc59710e0,2,31),(0x155b6d9f76c,3,4),(0x76c3e12d2,4,53),(0x1c9d16fe22,4,56),(0x7a3a17994,4,61),(0x5f1cc85d4,7,31),(0x49ccc416,7,40),(0xc484f1d4e,7,55),(0x3e40ca5624,7,60),(0x62436b0a0,13,13),(0x10961daec,13,32),(0x1c21a47c74,13,35),(0x279c518808,13,56),(0x54f94472a,13,57),(0x7fc55a966,13,59),(0x20485335d2,13,60),(0x1d17d9f1c,14,14),(0x80bc8d680,14,31),(0x1c0f209c18,14,35),(0x2b9bff447c,14,36),(0xbec97b48e,14,58),(0xac235904,14,60),(0x50442e304,15,31),(0x52ee9469c,15,35),(0x1022a86358,16,35),(0x59db11c62,16,59),(0xf88a001c,24,24),(0xc4fdbf0c8,24,25),(0x17f9e453de,24,47),(0x82445ff94,25,25),(0xfb32dfbec,25,32),(0x355183f32,25,55),(0xac235904,25,57),(0xca26cbe80,25,61),(0x19d8112a0,26,26),(0x355183f32,26,47),(0x103ca64ae,26,61),(0x13a8b67680,29,59),(0x1beb10a408,31,35),(0x2531c9c0c4,31,36),(0x1e36bf26b6,31,47),(0x5f166e9b8,32,32),(0x371e19148c,32,36),(0x576a6a04c,32,54),(0x4ca834748,32,56),(0xec7f2ba4,32,59),(0x23d9986dc,32,61),(0x2be376bfd8,33,35),(0x1ce279a140,33,36),(0x54539334cc,34,35),(0x1b2287b094,34,47),(0x3867cfedfc,35,35),(0x1a1bf5a1ba,35,56),(0x3f15e9dd02,35,60),(0x30dd3a2a10,36,47),(0x121b4eef94,36,61),(0xfa4005b,39,59),(0xdb12fa5,40,59),(0x134653704,41,59),(0x45b06f13,44,59),(0x149e76cb56,45,47),(0xef89a6157,46,61),(0x3a967eabc3,47,50),(0xcff66ade9,47,53),(0x12fc613fdc,47,55),(0x6c633ce22,47,58),(0x4bd844ba05,47,60),(0x17b22583c9,49,49),(0x17b22583c9,49,54),(0x1ae585e8a,49,55),(0xfc6a93f5,49,56),(0x1b59530a3d,49,57),(0x973b41cdf,49,59),(0x1a5ce87648,54,57),(0x1b66e3b0f8,55,59),(0x2eaaf8e7fa,55,61),(0xed82dcf58,56,59),(0x2492ca4755,59,60),(0x2346aad309,61,61)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 61
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t11697 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11697

namespace W113Vega13.C00.N11698
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11698
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11698.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 23 → CachedRows.Data := ![⟨2,0x3ea8a85c8c24ba3f14,0x110201000111,[.raw 2 0x35fdfd5 38 0x53d053c0a3b05360a2d0a240a220221021f060e191505370535021f02190218020f020d0a0f]⟩,⟨2,0x3e7cb310efe5b0bcfc,0x1001210111000,[.raw 2 0x1f7757f 38 0x5370535021f02190218020f020d0a0f053d053c0a3b05360a2d0a240a220221021f060e1915]⟩,⟨2,0x194a81a1863cab89f4,0x110101000120,[.raw 2 0x35ddfdf 27 0x12d020a3a23380a370a2c012814240a231a1a0419020d0a033217]⟩,⟨2,0x99d0ac08caebe5d88e,0x112001000011,[.raw 2 0x35fdff5 22 0x13402012a01290128012701261421141a461801af11]⟩,⟨2,0x4c408d7fc4eaf8dd8,0x20101111100,[.raw 2 0x3fdd55f 21 0x536052b0620021a02180a0b013c013a0138020708]⟩,⟨2,0x2d045233c0eda86924,0x1002100111100,[.raw 2 0x1fdf55f 34 0x53d01b43c0a3b50355033052f032a40214220421a018a184611021004831b013002]⟩,⟨2,0x432d8b16a21996deda,0x1021011000011,[.raw 2 0x1f75ff5 21 0x12b02053d053c053a05380420021f021a020f0a11]⟩,⟨2,0x8631b565591c1d2188,0x120100111100,[.raw 2 0x37df55f 21 0x53d053c053a05380420021f021a020f0a11012b02]⟩,⟨2,0x287046b94b34b84774,0x110101001120,[.raw 2 0x35ddf5f 27 0x12d020304053d053c053a05380a240a22041a0419020d0a071415]⟩,⟨2,0xb52d9d1f1b2891ecbc,0x1001010110021,[.raw 2 0x1f775fd 27 0x53d053c053a05380a240a22041a0419020d0a071415012d020304]⟩,⟨2,0x1aac241fbdde337e98,0x1001200110000,[.raw 2 0x1f7f5ff 22 0x13302012a01290128012701261421461f141a01af11]⟩,⟨2,0xb502924a2a4a5557e,0x110201001111,[.raw 2 0x35fdf55 25 0x3c3c373b0535052d02270a2318211c1f02117d130133020704]⟩,⟨2,0xe71878ab984002b3c,0x110211001111,[.raw 2 0x35f5f55 22 0x12a01290128012701261421461f141a01af11013302]⟩,⟨2,0x5ef64d11e6f292d6d6,0x2100111100,[.raw 2 0x3fdf55f 27 0x137020204053a1e381430192c01280a19081208101c0e080d7315]⟩,⟨2,0xc1cb80d554796db94,0x2110111100,[.raw 2 0x3fd755f 34 0x53d05300220021f021a04180a0d0f3c0f38052c1423022106120211080e020d2313]⟩,⟨2,0x5d81bc719bec489f82,0x110201000011,[.raw 2 0x35fdff5 26 0x13a0138013606012a01290128012701261421141a461801af11]⟩,⟨2,0xc8d1020755be40c74,0x1002100110000,[.raw 2 0x1fdf5ff 29 0x133020a3a0a39053719340a31052c01260420121f0e1a0211040e3219]⟩,⟨2,0x3b52c2776557b604c,0x2101110000,[.raw 2 0x3fdd5ff 25 0x13d0206040a3c0a3a05310221021f02180210020e0a030f13]⟩,⟨2,0x88d9321a2e6972ac5e,0x110101201100,[.raw 2 0x35ddf5f 40 0x53d4135012a0a24462332201a1f100e7d11053d053c053a05380a240a22041a0419020d0a071415]⟩,⟨2,0xa294de4ebd0b56a90,0x112011001111,[.raw 2 0x35f5f55 29 0xa3a0a39053719340a31052c01260420121f0e1a0211040e3219013302]⟩,⟨2,0x4791d3b686ac9aa5c4,0x1001011200011,[.raw 2 0x1f75ff5 36 0x53d4135012a0a2446231a1f3219100e7d11053d053c053a05380420021f021a020f0a11]⟩,⟨2,0x210a04239e1ff2214,0x110210001111,[.raw 2 0x35f7f55 21 0x53d053c053a0538061f021a020f0a0f0133020604]⟩,⟨2,0x692d46e4de38807a4,0x1021010000011,[.raw 2 0x1f77ff5 24 0x13c020704012a012901280127012614214620141a01af11]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11698.length) := [(0x61999d336418f495a,3,40),(0xc5ab1b87b6b40301cc,6,18),(0x645149194aa4ed218,6,39),(0x1500c5eca59744d130,6,40),(0x4bf5fbcb01b0c04d104,6,53),(0x2382f7c368cea50ff8,7,40),(0xb469966582fdbeecc8,13,18),(0x32448baa6812c69ef0,13,25),(0x83abf77c87f0a732a,13,40),(0x1d5d577c5088eefc06,13,53),(0x1768eb4e6ca0c71f6a6,13,56),(0x18607ff9d5f32cf65da,13,60),(0x16752944f8e577cc5c,14,14),(0x115248f3d6ebde4704,14,16),(0xc5823b3609925def8,14,26),(0x898c539ca64eec2d40,14,35),(0x163bd35b648ca1f6276,14,49),(0xa5d076cae2a23704dc,14,53),(0x9885577871c1018f44,15,26),(0x11af0423132fe0b030,15,31),(0xa48069022fa2caf550,15,32),(0x9c37bfaa57be39d876,15,58),(0x52b7567f63e5f0e50,17,59),(0x62a06bc11620e38ddc,19,59),(0x2cf95dd4166eb1cfb0,20,59),(0x70d07d2f77a40d05fc,24,24),(0xf5fa2f1546617958c4,24,36),(0x7a260f4c5e14a0ab54,24,50),(0x22d1b95d7b341308520,24,53),(0x11734d734faeef684d8,24,61),(0x5c20fe570321296cdc,25,25),(0x287421c6b08b3338ec,25,26),(0x219851a577420bdbea0,25,61),(0x8753cfd0955f4e247c,26,26),(0x562ee08269bc942920,26,45),(0x78079db823713ca9a0,26,59),(0x9c37bfaa57be39d876,29,59),(0x23f72ec9f4580c8234,30,35),(0x5d49a938bd21ed7f58,31,31),(0x71b94ab25c10bb24c,31,38),(0x1fd4abfe29366a49a,31,42),(0xa2eda7952093cd42fa,31,47),(0x2c358a57aff7b1b878,31,49),(0x3d8635c61277857b4c,31,53),(0x3455283eb964b8e6d4,32,32),(0x8761697776297c150,32,40),(0x3e7049cee1d3e65f06,32,50),(0x15a5355f02ae3edbd60,32,55),(0xeb46cb7e30897faaea,32,56),(0xdd25703fa3f147805e,32,61),(0x11b7dce6096eab3109c,33,56),(0x15c9313efad5129d5cc,33,59),(0x11737c0333d6e921938,33,60),(0x10037781b671d0f05a,35,38),(0x273c8e6b833aba7a8c,35,41),(0x246c004aadf61befc,35,42),(0x75dd8ad88767aff8c,39,47),(0x184485507e2c79332b,42,47),(0x50c3ef450b1104abe,42,59),(0x198c420a0558ff84531,47,53),(0x47babe601b7d466d74,47,58),(0x4b5389f44b5c2391c2,59,60)]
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
theorem conclusion : AffineWireTree.Solves t11698 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11698

namespace W113Vega13.C00.N11701
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11701
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11701.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 26 → CachedRows.Data := ![⟨2,0x4148818fffa8a2e801ed6,0x1001210111100,[.raw 2 0x1f7755f 26 0x12a01290128012701261421141a461801af11013a0138013606]⟩,⟨2,0x8f1ad2e4f6d6a1ed2a986,0x1001012010011,[.raw 2 0x1f77df5 19 0x13d020f350a2414230a20041f021b040e190f]⟩,⟨2,0x16b542769ee36e0281c19,0x12011000111,[.raw 2 0x3df5fd5 14 0x1390207020206013a0138012e06]⟩,⟨2,0x180cc7fb9400505f0eb06,0x112011000010,[.raw 2 0x35f5ff7 23 0x131020a3a0a360535053302210220021a0218020e0a13]⟩,⟨2,0x1319a331e58f068b3c7492,0x112011000011,[.raw 2 0x35f5ff5 19 0x130020535053302210220021a0218020e0a0f]⟩,⟨2,0x20c67bb47cdebce82fa9,0x112011000111,[.raw 2 0x35f5fd5 8 0x130020204012e02]⟩,⟨2,0x23f36ba444366575e63e4,0x1001011010021,[.raw 2 0x1f75dfd 31 0x13d02053b053a0a370a350534142d14231e2206210220041f021a0610231b]⟩,⟨2,0x9ecfd3403a85f8e537692,0x1001210111000,[.raw 2 0x1f7757f 36 0x48d3c323b04bf373232122902283224141f1e1901dc1801dc0f08fe17013a0136012d06]⟩,⟨2,0x1cc6631aac123b328aa2a,0x110211000110,[.raw 2 0x35f5fd7 12 0x12d020704013a0136012e06]⟩,⟨2,0x1afe086d2bb74209be1b96,0x1001010110020,[.raw 2 0x1f775ff 35 0x13d013b013a0137012d022402230e053a05363c35052d012a3c232e21181f0c0e7813]⟩,⟨2,0x81d6e1c96025e49860110,0x21001000011,[.raw 2 0x3f7dff5 22 0x13902012a0129012802261421141a0a103c0f01af11]⟩,⟨2,0x7c192edd0e6f088d35601,0x12001000011,[.raw 2 0x3dfdff5 27 0x13902233a193205310221081f061e041d161806110610060d4b17]⟩,⟨2,0x931767163d2b108c39111,0x112001000011,[.raw 2 0x35fdff5 22 0x13402012a01290128012701261421141a461801af11]⟩,⟨2,0x95a1f0581d9d8a05484e8,0x110201000111,[.raw 2 0x35fdfd5 36 0x13a0136012d06048d3c323b04bf373232122902283224141f1e1901dc1801dc0f08fe17]⟩,⟨2,0x61ed33edda94316a56484,0x1002100111100,[.raw 2 0x1fdf55f 19 0x535053302210220021a0218020e0a0f013002]⟩,⟨2,0x1401d49cd016ba37e662c,0x1002100111000,[.raw 2 0x1fdf57f 8 0x12e020130020204]⟩,⟨2,0x8296473ec9033e28aab96,0x110201000011,[.raw 2 0x35fdff5 26 0x13a0138013606012a01290128012701261421141a461801af11]⟩,⟨2,0x5f14e6098d7e0ec3500aa,0x110101001120,[.raw 2 0x35ddf5f 10 0x12d020304013d022204]⟩,⟨2,0x159fb0f2a2a9dd8a1597a,0x110102101100,[.raw 2 0x35df75f 19 0xf350a2414230a20041f021b040e190f013d02]⟩,⟨2,0x284fb18fb956293b96960,0x1002011010011,[.raw 2 0x1ff5df5 27 0x13d02053b0f3a0a3905370a350a2d0a220420021f021b020f0f17]⟩,⟨2,0x19ad28f339232be42c444,0x110211001110,[.raw 2 0x35f5f57 25 0x53c0531052d0221021f021e0218020f0f11013a0136013306]⟩,⟨2,0xcd0043dc205e21d35aecc,0x120101111000,[.raw 2 0x37dd57f 37 0x3c3c01b438019b370a2801f0233e21722026191c10220f0e0d03d117013b013a0136020208]⟩,⟨2,0x878b74e1c3dec075cac14,0x2100111000,[.raw 2 0x3fdf57f 22 0x13702012a01290128012701261421141a460e01af11]⟩,⟨2,0xea35c34aec4b6ca99c578,0x110101201100,[.raw 2 0x35ddf5f 21 0xf350a2414230a20041f021b040e190f013d022204]⟩,⟨2,0x1fc5b269f369fcf66c596,0x110101201101,[.raw 2 0x35ddf5d 35 0x193a19360f350a2414230a20041f021b040e1913013d013b013a0137012d022402230e]⟩,⟨2,0x12fc6fdd48a730c2b3760,0x1120110101100,[.raw 2 0x17d775f 21 0xf350a241423041f021b0a0f040e190f0139020404]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11701.length) := [(0x47135c63d087029340024c,12,33),(0xf509869d3a4e769145700,13,14),(0x4cfb49ac4ce603ea86920,13,18),(0x14c3a0d3b6c90f320394,13,40),(0xc6371c4a9777e22b1c1f2,13,60),(0xaa9e0660cebb1a5ae75a0,14,14),(0x197f33a42dc9662532d64,14,29),(0x27a0389972e994680cbc8,14,33),(0x121dd34f2bebd3f2c95010,14,59),(0x129a6a34d519a2ab6270e0,15,15),(0x25346fedf0bbc77bcee4b4,15,60),(0x1a9e14e3a49f97b63bedc,16,31),(0xaa205566e466eeeb14774,16,60),(0x1ba3710c7ee4f961f5834,17,17),(0x283a8dffe813de5790cc08,17,50),(0xa937317475e3558d46bdc,17,51),(0x17b5544a20e1311d23ce34,18,33),(0x13d7676c8e07beff47cc6,18,55),(0x12cf19c9fbffe98fb5dc60,18,61),(0x1e7d43b37744aa45b21be4,20,36),(0x2bdbaf65e24cf6b6a8356,20,60),(0x4b208c2f2d6f9a75cc6fe,22,61),(0x5bf4c34b0901c033296a,23,51),(0x2be699ade46fc05db74b4,23,55),(0x28c81d0f4b935e8bae6bb4,24,24),(0xcb6e7a968efa010bc93ac,24,25),(0x7725c59e33a975646c,24,42),(0x2a41c3a55895b0d0b32894,24,53),(0x754973c18899b2d55e3a8c,25,51),(0xa51242cb25a067f5d1090,25,59),(0x3cae6a8b5446aaba2e1680,26,35),(0xb75090f9310ad64f48924,26,60),(0x58b848555021a8920860,29,32),(0x107c18508482d112cd8ab8,29,54),(0x17bf025fc1947383b60e88,29,56),(0x64064dc3233fb1248af58,31,31),(0x32f76adb35123d3081800,31,42),(0xb550caf814daae145eecc,31,52),(0x35bc6b2349271e1e50229c,31,53),(0x22080ff6314a156492d8d8,31,59),(0x66b0aff9a053362703e28,32,32),(0xcdb631064772baf879864,32,33),(0x10868587f17ba5c606f5e,32,40),(0x6cf110ecd2ae381952958,33,33),(0x12ad544fe998631e8fea0,33,54),(0x1c9d44f87524ed1b702f30,33,56),(0x6ec60deebea6012bf8c1a,35,38),(0x334e0a076fc28d8156b8e,35,39),(0x12dfd6161089dca08035cc,35,41),(0xe65ad6ddd2e6b50a7881,38,50),(0x43b35159814668560f848,38,51),(0x1647693ba0bd2619d4df6,38,54),(0x56a685cacb8e43a29fef1,38,56),(0x464dacb8559d25a71b7d9,38,57),(0x44158cdba6d326020398,39,58),(0x25d22c033b194e65924d,40,40),(0x73a672097aaa3de7b4b6,40,49),(0x6a0b201ab269b6997901,40,56),(0x1a4e8e5f9ecebc307bd03,40,61),(0x13485767de09367173bc8,41,54),(0x13801a72f0088a8804c87,41,57),(0x1418e5d4eb5bd98f70511,42,55),(0x1a947f3d5cfc32b340d8,42,58),(0x3530d60b9a54f5b192cec,47,47),(0xb15e6d02d60c9e46f1e13,53,61),(0xa1c478215956309167e0f,59,60)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 4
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
theorem conclusion : AffineWireTree.Solves t11701 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11701

namespace W113Vega13.C00.N11702
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11702
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11702.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 23 → CachedRows.Data := ![⟨2,0x187bd3da29d21c0c16a,0x110201000110,[.raw 2 0x35fdfd7 29 0x12d02053c0a3b1e3a0f3714365a3304281e24241f241a021904187819]⟩,⟨2,0x61c6b5f41d6b5e214d2a,0x110101000120,[.raw 2 0x35ddfdf 27 0x12d02053c0a3a3c380f370a2c02281e241423301a0219040d5017]⟩,⟨2,0x30f26e5bb60191342214,0x1002100111100,[.raw 2 0x1fdf55f 19 0x535053302210220021a0218020e0a0f013002]⟩,⟨2,0x445f308ad82226ee6e10,0x1001210111000,[.raw 2 0x1f7757f 36 0x48d3c323b04bf373232122902283224141f1e1901dc1801dc0f08fe17013a0136012d06]⟩,⟨2,0x1002e471eea2ad1b8a7a,0x12011000111,[.raw 2 0x3df5fd5 14 0x1390207020206013a0138012e06]⟩,⟨2,0xef2a8d0fccca9043f6e,0x112011000111,[.raw 2 0x35f5fd5 8 0x130020204012e02]⟩,⟨2,0x31df7f51b536f41c01dc,0x120100111100,[.raw 2 0x37df55f 8 0x13d020404012b02]⟩,⟨2,0x11e113ab2f0444b9acac,0x110201000010,[.raw 2 0x35fdff7 19 0x13802233a2336012a01280a210a1a18183c0f]⟩,⟨2,0x72a23d93ad3ddf22d93c,0x110201000011,[.raw 2 0x35fdff5 26 0x13a0138013606012a01290128012701261421141a461801af11]⟩,⟨2,0x121db02d0b061c5e37ba,0x112001000011,[.raw 2 0x35fdff5 22 0x13402012a01290128012701261421141a461801af11]⟩,⟨2,0x1d1403576e456efa9a7a,0x112001000111,[.raw 2 0x35fdfd5 36 0x13a0139012d06048d3c323b04bf373232122902283224141f1e1901dc1801dc0f08fe17]⟩,⟨2,0x2b306d1cd095ef5623bc,0x1002100111000,[.raw 2 0x1fdf57f 8 0x12e020130020204]⟩,⟨2,0x1697cf9eb20846700078,0x110110201100,[.raw 2 0x35d7f5f 31 0x13d0207040539053805360a3314230421041a061902120211020e0a0c1919]⟩,⟨2,0x10fafc0a26c52a644cc0,0x1020110111100,[.raw 2 0x1fd755f 17 0x536052b0220021a0218040f0a0d013402]⟩,⟨2,0x32624f361bd288a7238,0x1001010111020,[.raw 2 0x1f7757f 33 0xf3c053b0f380a37053205310a2302200a1a0219060f0a041919013a0136012d06]⟩,⟨2,0x9f6905b7bbb87aad1e6,0x1001010111021,[.raw 2 0x1f7757d 27 0x53c0a3a3c380f370a2c02281e241423301a0219040d5017012d02]⟩,⟨2,0x3ec617eb2e9b8b7a6e64,0x1021011000011,[.raw 2 0x1f75ff5 8 0x12b02013d020404]⟩,⟨2,0x27d5ea9269f0d5f20b42,0x120100101100,[.raw 2 0x37df75f 17 0x13d020536052b0220021a0218040d0a0d]⟩,⟨2,0x280c6fa0c785d959d286,0x110100201100,[.raw 2 0x35dff5f 22 0x13d02012a01290128012701261421141a461901af11]⟩,⟨2,0x446a55addbb818611a0,0x1001011200010,[.raw 2 0x1f75ff7 27 0x53c143805351e23021f06190818040e1411013d013a0136020408]⟩,⟨2,0xd2861044a1d0516b33c2,0x1001011200011,[.raw 2 0x1f75ff5 17 0x53d0535021f0619020e0a0b013d020404]⟩,⟨2,0x2fc2a76d7b32eca8f054,0x20101111000,[.raw 2 0x3fdd57f 25 0x53c05390537053604200219040f0a0f013b023a0136012d08]⟩,⟨2,0x93deac18ea5a3736e8,0x1001200111001,[.raw 2 0x1f7f57d 12 0x13a0136012e06012d020704]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11702.length) := [(0x3051e8a7b9a2395d3704,2,42),(0x11ff79370a249baf05b78,12,33),(0x2573e1dc7d6b5ce773d0,13,33),(0x2aa3d5e7512658b58988,13,52),(0x145d0ddf666e0cb572764,13,60),(0x68bcda76d9471fe767a8,14,14),(0x26a15071f2ff33838fb4,14,26),(0xefc377fddf25a15fab0,14,27),(0xce98d6e83fedc7e639a,14,49),(0x12acb680395eefca67ce4,14,52),(0xbf16b0384c834c36f832,14,55),(0x5764d952e71742af2e76,14,59),(0x41039bed996711805098,15,15),(0x4d0d420c20b42371a8,15,33),(0x1f2669cbc83963cac216e,15,58),(0x1c7820083d49cbd949280,15,59),(0x12aeb9c4ab6be5154ca8,17,17),(0xc6480f7081df45db990,17,25),(0x21377f21f6f934f99610,17,50),(0x299655c5839eff304a08,18,33),(0x76382e93452f75250d08,19,25),(0x2226ac05a66fdadeae,19,58),(0x1159fa76e90b52a59c126,19,60),(0xbe3ace1ba99de7aa92b0,22,60),(0x5742b2a6e170d2d44fc8,23,54),(0x40d0eca98511373dd260,24,24),(0x10cd34e0923b7694c258,24,51),(0x502fa28c71547f9b2032,24,53),(0x145eae430288ab24e0a8,25,25),(0x114cfe5d4cea88dc4dd86,25,55),(0x14a7a11b8c47c353f7fe0,25,57),(0x6cb653281fe9c292d2b2,25,60),(0xf6d0b849a0e6d9422ab8,26,35),(0x10cfccec3deed5a2ccee6,26,60),(0x31c1ec2e5030c9e878b4,27,50),(0x3d500d3559ed703c736e,27,52),(0x6dd4ff5a1374ad0e9c6,27,57),(0x1239eed94719925b14de0,28,36),(0x21346332a3cdab6e133a,28,56),(0x6dc0ebb61413f1ef52ba,29,56),(0xbe4d9b81ee8c4c422c14,30,35),(0x4c33be5b6e7547bbed2,31,42),(0x5cc123153521c4d78e,31,51),(0x1aea48dfc18d42ed72ea,31,53),(0x4e8c9f966b3441901716,31,54),(0x427b7b3616e5e2d09b40,31,57),(0x5a48c0cf381164d4662,31,59),(0x22296a04248fecd30e44,32,33),(0x111337c97c6a5348c6960,32,55),(0x240e36f8a36d9097fe9c,33,33),(0x9f7cedf36f60944af79c,33,35),(0x89bf859716be39e20b52,33,56),(0x1e939777f53986f087ac,36,39),(0x2409bd4088f17648efb,38,51),(0x34656ac3c55bd8d6713f,38,55),(0xa390a1dd8eb4b957acd,38,57),(0x8189b4d4ff14cb279a3,38,58),(0x4abae712adaf945532a,38,59),(0x765d8a5c14a9c56133f,38,61),(0x5da2edfa069414bcabd,39,47),(0x6c5f5d7c2767a1f3266,40,52),(0x45d88398df32b95943a,40,55),(0x6bd3ffd7823f527851f,40,57),(0x9998583ba822427df4b,40,58),(0x9d0db23dfce20d2be3b,41,58),(0x3eebaa10b22d6827d85,42,47),(0x52e286296d19e84a70,42,49),(0x4c140b6ce27a273a62a,42,57),(0x1743d6288a3996ccb536c,60,60)]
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
theorem conclusion : AffineWireTree.Solves t11702 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11702

namespace W113Vega13.C00.N11703
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11703
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11703.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x1a355886d0704,0x110201000111,[.raw 2 0x35fdfd5 21 0x12d020004053b0537021f021902180212020f0a0f]⟩,⟨2,0x17a0921cc9b2e,0x112011000011,[.raw 2 0x35f5ff5 19 0x130020535053302210220021a0218020e0a0f]⟩,⟨2,0x4b05d612ddc46,0x1001010110021,[.raw 2 0x1f775fd 25 0x53c0a3b0a3a0a3805370a24041a061914001413012d020304]⟩,⟨2,0x1be0724fc075c,0x1001210111000,[.raw 2 0x1f7757f 21 0x53b0537021f021902180212020f0a0f012d020004]⟩,⟨2,0x24955228247b4,0x1002100111100,[.raw 2 0x1fdf55f 19 0x535053302210220021a0218020e0a0f013002]⟩,⟨2,0x2d5f9412b436a,0x110201000011,[.raw 2 0x35fdff5 24 0x138020004012a01290128012701261421141a461801af11]⟩,⟨2,0x121f5829598,0x2110111100,[.raw 2 0x3fd755f 12 0x13702070202060134020c04]⟩,⟨2,0x9856b13191f6,0x2100111100,[.raw 2 0x3fdf55f 27 0x137020204053a1e381430192c01280a19081208101c0e080d7315]⟩,⟨2,0x2a0b170271892,0x110101001120,[.raw 2 0x35ddf5f 25 0x12d020304053c0a3b0a3a0a3805370a24041a061914001413]⟩,⟨2,0x2b753dbf5c948,0x120100111100,[.raw 2 0x37df55f 25 0xa3c053b053a053705350a2304210220021f020f1415012b02]⟩,⟨2,0xb2a7a9a0c338,0x1001200110000,[.raw 2 0x1f7f5ff 22 0x13302012a01290128012701261421461f141a01af11]⟩,⟨2,0x18a7c24169bae,0x2100111000,[.raw 2 0x3fdf57f 22 0x13702022a0128012701261421141a3c0e0a0d01af11]⟩,⟨2,0xa9b43ddcce0e,0x2101111100,[.raw 2 0x3fdd55f 27 0x53905370220021f0219021802110a020a11013b013a0138020008]⟩,⟨2,0x32b102e9a080,0x120101111000,[.raw 2 0x37dd57f 29 0x1938053701280a2302210a20061a0219020f0a032315013b0202020006]⟩,⟨2,0x2c9ee8d57c40,0x120101111100,[.raw 2 0x37dd55f 24 0x12a012901280127012614214620141a01af11013b020004]⟩,⟨2,0x18186d06ec362,0x1001011200011,[.raw 2 0x1f75ff5 36 0x53c0f350a23061f0a19040e140d0a3c053b053a053705350a2304210220021f020f1415]⟩,⟨2,0x364d9098d8f5c,0x1021011000011,[.raw 2 0x1f75ff5 25 0x12b020a3c053b053a053705350a2304210220021f020f1415]⟩,⟨2,0x345c38c9ee5c4,0x110101201100,[.raw 2 0x35ddf5f 36 0x53c0f350a230820061f0219040e140f053c0a3b0a3a0a3805370a24041a061914001413]⟩,⟨2,0xf74027838ec0,0x112001000011,[.raw 2 0x35fdff5 22 0x13402012a01290128012701261421141a461801af11]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11703.length) := [(0xbc552006d8d78,6,18),(0x3cac68af4b19ea,6,53),(0x17a0921cc9b2e,7,40),(0x6afeb6c89b8,7,42),(0xe9da371ad59d8,12,33),(0x18731c06fd298,13,18),(0x51f1eb7e97a6,13,40),(0x572f2e5acbc5a,13,53),(0x2d65af22fc9b8,14,14),(0x829e57edfc4e8,14,35),(0x5f67410dfb5a8,14,49),(0xa15354b8a6e8,14,52),(0x24cf6cd3d3728,14,53),(0x4288841d0e1ca,14,56),(0x21e5c5353c83c,14,57),(0x11d6137dd605b0,15,35),(0x45b11dc761266,15,58),(0x45b11dc761266,15,59),(0x1d43735b7b208,18,33),(0x300baac453de,19,58),(0x6ae72c02fd20c,24,24),(0x56874397f218,24,25),(0x1036c9b8d93488,24,35),(0x91fefc4e9e0e4,24,36),(0x1e9f177aeab6,24,42),(0x102f9f9e102dc2,24,53),(0xa4db0fbb7206,24,58),(0x3c35690209d08,24,60),(0x551830366ce20,25,25),(0x13ae3de34dcfa,25,49),(0xbd9caf82832c,25,50),(0xbc176616f4132,25,52),(0x52ff2981c0cfe,25,55),(0x1f8808db76026,25,57),(0x1001e053040b88,25,60),(0x927eed353d5c,26,26),(0xae0e8f222b958,26,35),(0xdbd63942cec24,26,36),(0x3cd3d3f3ca396,26,58),(0x300baac453de,30,47),(0x51357a5b2f13c,31,31),(0x4ca8ae3fe05b4,31,32),(0x365a1fa7bdb6c,31,35),(0x2b3d274881c68,31,47),(0x93314ce1b8afe,31,53),(0x44e43deee43c2,31,59),(0x9e6777b0cf386,31,60),(0x5ca304651082,32,40),(0x111c684883c,32,42),(0x46b4e5691db2e,32,53),(0x2156bc0fa2326,32,54),(0xd461b9b61153e,32,55),(0xb21572ed8bfd8,32,56),(0x102063dce39fde,32,60),(0x22dfac2451824,33,33),(0x338700c28abd8,33,36),(0x314675ce6951c,33,58),(0x4599ea05401cc,35,47),(0x1002cafcda50,41,58),(0x4a8cd06be0ed,42,47),(0x781d2aead1ab,47,58),(0xc1b89ffef9a10,58,60)]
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
theorem conclusion : AffineWireTree.Solves t11703 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11703

namespace W113Vega13.C00.N11707
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11707
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11707.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 28 → CachedRows.Data := ![⟨2,0x57d9ee6624f31a2fdd00f0,0x1001210111000,[.raw 2 0x1f7757f 29 0xf3d053c19370532052c01280a2402190c1808100a073c17012d020004]⟩,⟨2,0x36dd4ac2458b541c34e494,0x1001210111100,[.raw 2 0x1f7755f 24 0x12a01290128012701261421141a461801af110136020b04]⟩,⟨2,0x6ce8caa122eb894bccb5f8,0x12011000011,[.raw 2 0x3df5ff5 27 0x1390207040537053505320221021a0211020f020e0a0b0a020f15]⟩,⟨2,0x18b6f864a27d18811010bc,0x112011000010,[.raw 2 0x35f5ff7 21 0x131020535053302210220021a0218020e14000a11]⟩,⟨2,0x19993cbed43c05713a2204,0x112011000011,[.raw 2 0x35f5ff5 19 0x130020535053302210220021a0218020e0a0f]⟩,⟨2,0x25e1369e6c076b6bc3560c,0x1001012010011,[.raw 2 0x1f77df5 19 0x13d020f350a2414230a20041f021b040e190f]⟩,⟨2,0x6cb3946d0416a4a17e30d0,0x1001010110021,[.raw 2 0x1f775fd 12 0x13d022204013b0137012d06]⟩,⟨2,0x10bf9380512124abbf4774,0x112011000111,[.raw 2 0x35f5fd5 8 0x130020204012e02]⟩,⟨2,0x3367cd595f48254eb30aec,0x1001010111020,[.raw 2 0x1f7757f 10 0x13c022204012d020004]⟩,⟨2,0x15bd684ace8ab959c465cc,0x1001010111120,[.raw 2 0x1f7755f 32 0x3c3c053537333c31412d02260a231620741a02181410040f01eb190136020b04]⟩,⟨2,0x2717d5cc4349cd88653c94,0x1001011010021,[.raw 2 0x1f75dfd 27 0x13d020537053505340a2d0a230a220221021f021a0210020f0f17]⟩,⟨2,0x994306815de5b44b5dc1a,0x1002100111100,[.raw 2 0x1fdf55f 19 0x535053302210220021a0218020e0a0f013002]⟩,⟨2,0x7514d4a2d89e3599d81618,0x21001000011,[.raw 2 0x3f7dff5 22 0x13902012a0129012802261421141a0a103c0f01af11]⟩,⟨2,0xb82f76382ad00bcbf9877c,0x112001000011,[.raw 2 0x35fdff5 22 0x13402012a01290128012701261421141a461801af11]⟩,⟨2,0x65c4b1eb2a10bcb89c25a4,0x110201000011,[.raw 2 0x35fdff5 24 0x136020b04012a01290128012701261421141a461801af11]⟩,⟨2,0x1bfc042ba784bf5bb50d48,0x110211000110,[.raw 2 0x35f5fd7 10 0x12d020704012e020004]⟩,⟨2,0x20d713c54ed5e9287a318e,0x1002100111101,[.raw 2 0x1fdf55d 21 0x535053302210220021a0218020e14000a11013102]⟩,⟨2,0x282229f53fef3d84099d8,0x1101210111100,[.raw 2 0x177755f 17 0x193201260a1f0a1a02180a0b1e0d013602]⟩,⟨2,0x799a7ebe123544fc0337bc,0x110101001120,[.raw 2 0x35ddf5f 12 0x13b0137012d06013d022204]⟩,⟨2,0x10c84a0f6a15440560d50c,0x1002011010011,[.raw 2 0x1ff5df5 23 0x13d020a37053505340a220220021f020f040e0a020a13]⟩,⟨2,0x3b18f82dd168275b71a20c,0x110102101100,[.raw 2 0x35df75f 19 0xf350a2414230a20041f021b040e190f013d02]⟩,⟨2,0x30b1a0b594e8c183aae316,0x2100111000,[.raw 2 0x3fdf57f 22 0x13702012a01290128012701261421141a460e01af11]⟩,⟨2,0xc25df3965d7b29aa40352,0x102100111001,[.raw 2 0x37df57d 29 0x137020b020006053c1e3a0539052f01260a230a1a0418020f100e2815]⟩,⟨2,0x1b4375aaa6e6ff61d831c,0x102100111101,[.raw 2 0x37df55d 37 0x137020b0202020008193d0a3c373a0a3505330f31192c0126322302190618060f120e501b]⟩,⟨2,0x6c982fe56c6f8fefb27cc8,0x110101201100,[.raw 2 0x35ddf5f 21 0xf350a2414230a20041f021b040e190f013d022204]⟩,⟨2,0xdc555bf0dd6f780c5ac44,0x110211001110,[.raw 2 0x35f5f57 28 0x1e3c1e311e2d01260a210220241f0a1e0c180c100191150133020004]⟩,⟨2,0x86a3c6e8803f11cc06048,0x110211001111,[.raw 2 0x35f5f55 22 0x12a01290128012701261421461f141a01af11013302]⟩,⟨2,0x11beb7bb74982d0eab8528,0x1110011002111,[.raw 2 0x15f5fd5 6 0x13b02013702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11707.length) := [(0x2ea069ec85b91128bb37ec,2,42),(0x1ee9f2caafe1f29dcd16b0,13,13),(0x2638a51a71e9ccbb541a88,13,14),(0xd9fcfa2c48e291697634b8,13,61),(0x259fc80808b8c5a4b31048,14,14),(0x203af9f9268f9e6f15f748,14,25),(0x78aebbd208301417141380,14,29),(0xfbd151bf2a47e46bc617a4,14,49),(0x1a114c1756e68e5a236338,15,15),(0x1d9620acd468df3713c8b0,15,31),(0x750919adf54b4428dbed0,15,40),(0x1f5c220d8e926d733f4de7c,15,59),(0x61d613d6d4106b64383710,16,31),(0x1afca1c020982f5cb4c720,17,17),(0x2c9633f5855eff6a28158,17,18),(0x1ea3b5cacdbcedd19500a24,17,50),(0xb4e832bd997fd2cfdb4908,18,33),(0x2d0cca347db7e6f2adc694,18,50),(0x1c8fdde44a1a1c95cbbb30,18,60),(0x6fe21d7bb9d98d5413a820,18,61),(0x11fed250376a3c70c2ebc78,20,36),(0x13049efab571cead5eb5ce0,22,35),(0x1180c46190b875c1b921088,22,61),(0xf26a79ad281763b68d74c,23,51),(0x177317da4dddef42204d220,24,24),(0x496a822cdf829eeb167de0,24,53),(0x5986dda2abb3316434220,25,26),(0x2ddb32de9631ae10ed55a80,25,51),(0x5fe95cad6a504962ea78c4,25,53),(0x6d34ffb5aab30fd7daf5c,26,26),(0x211be3e5a406656ad6d5f78,26,35),(0xc4acbd0dceeb86aec98ae8,26,59),(0x2539a469fbeb2f0203a5a8,29,32),(0x8ff69281bb51e386175e3c,29,54),(0x62ca051acd9794c8f175c0,29,56),(0x13dc4c06472c72e16274c0,31,42),(0x11998f31333cf98ac67cf80,31,49),(0x292f0fed0017b3416836c30,31,53),(0xced2045b5fbb117f8f09f8,32,33),(0xb1bce3ac0a744a7725ebc,32,40),(0x9419fc827bf263074afa00,32,52),(0x135635548a944040bb04544,33,54),(0x5fefc3e1c54ae85bf8e4ec,33,56),(0x19277c47466755d25fc2f04,33,59),(0x6d9f8967f6628ab1b58344,35,38),(0x56fdc3792f6fe5238c806c,35,39),(0x665fc537b84081f9dd6198,35,41),(0x145d771c4a812f71e93c7c,36,39),(0x330ca7d05fea440794cea4,38,53),(0x24ebcea4a0a429199e5628,38,54),(0x9489a488644b0979fdc96,38,56),(0x892eb44b916375a44f3ca,38,57),(0x16eb7facebb08f9d61bbf6,38,58),(0x79f0af75218876b8381b3,39,56),(0x3c32a502e77bf4424e685,39,58),(0xb1ee0b90a09c7d7b1f81,40,40),(0x74863f0230a19a34c2c54,40,49),(0x12c2593fb080ab2da63440,40,61),(0x2100f3940b0eb8b929aabe,41,57),(0x897e1b3e225713e88f7f0,41,61),(0x3459eab7d5a5aded90130,42,57),(0xa39fea8ec4bb65e15e441,47,47),(0x2e32f4436db78a4dcbbbd8,49,49),(0x1166e57eddfd29244c0c2d2,53,60)]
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
theorem conclusion : AffineWireTree.Solves t11707 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11707

namespace W113Vega13.C00.N11708
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11708
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11708.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0xa575aa1a8c1cbccdd8,0x112011000111,[.raw 2 0x35f5fd5 8 0x130020204012e02]⟩,⟨2,0x15af25e028ccffbc524,0x110101000120,[.raw 2 0x35ddfdf 30 0x12d02053c463819371e2c032832241e230221481a0a19020d3c0b018719]⟩,⟨2,0x21c36ef29be2aaea32,0x110201000010,[.raw 2 0x35fdff7 17 0x13802012a01280a210a1a181846003c0d]⟩,⟨2,0x1981fca49d3bf6609e4,0x110201000011,[.raw 2 0x35fdff5 24 0x134022404012a01290128012701261421141a461801af11]⟩,⟨2,0x4719a4d33fb689e9b8,0x1001210111100,[.raw 2 0x1f7755f 24 0x12a01290128012701261421141a461801af110134022404]⟩,⟨2,0x7dd939e60f3a267f6c,0x1001210111000,[.raw 2 0x1f7757f 31 0xa3c053819370f320f2c01280a24061f0a1912180410040f4b19012d020004]⟩,⟨2,0xfa3a1a43ca831893aa,0x1002100111100,[.raw 2 0x1fdf55f 19 0x535053302210220021a0218020e0a0f013002]⟩,⟨2,0x832a0d5026c30ec550,0x1002110111100,[.raw 2 0x1fd755f 22 0x12a01290128012701261421141a461801af11013402]⟩,⟨2,0x154e452e86db12b54a0,0x110100201100,[.raw 2 0x35dff5f 22 0x13d02012a01290128012701261421141a461901af11]⟩,⟨2,0x9ad1eb7ff7e584a8cc,0x120100111100,[.raw 2 0x37df55f 8 0x13d020404012b02]⟩,⟨2,0x36e565e6191ee2f47e,0x1001010111120,[.raw 2 0x1f7755f 32 0x53d3c3c373337313c2d02260a2314206e1a02181410020f01e1190134022404]⟩,⟨2,0x5c18ec25ec0d260cb6,0x1002100111000,[.raw 2 0x1fdf57f 8 0x12e020130020204]⟩,⟨2,0x2f54ca514019ed6798,0x1020110111100,[.raw 2 0x1fd755f 17 0x536052b0220021a0218040f0a0d013402]⟩,⟨2,0x4889f9899d9f81aa46,0x1001010111020,[.raw 2 0x1f7757f 10 0x13c022204012d020004]⟩,⟨2,0x4586efe82810bfb6fc,0x1102100111000,[.raw 2 0x17df57f 31 0xa3d0a3c053705351432052c0221021a0412020f140b231701390207020206]⟩,⟨2,0x1d407b8e0df870b068e,0x1021011000011,[.raw 2 0x1f75ff5 8 0x12b02013d020404]⟩,⟨2,0x3aed83798fa0528014,0x1001011200011,[.raw 2 0x1f75ff5 17 0x53d0535021f0619020e0a0b013d020404]⟩,⟨2,0x142a5a8f13bf44fceec,0x1001011210011,[.raw 2 0x1f75df5 22 0x12a01290128012701261421141a461901af11013d02]⟩,⟨2,0x2658846f558976f632,0x112001000011,[.raw 2 0x35fdff5 22 0x13402012a01290128012701261421141a461801af11]⟩,⟨2,0x764dc5e013f733b560,0x112001000111,[.raw 2 0x35fdfd5 31 0x1340202040a3c053819370f320f2c01280a24061f0a1912180410040f4b19]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11708.length) := [(0x36a0274ac5bc663026,0,41),(0xaad1a7cbcd23f65fc8,2,42),(0x4b936ba54c246a0a6,13,40),(0xf3f95d9efeadc2a6c8,13,57),(0xc0be4c26fd0dd7f1d4,13,59),(0x635ce549d6e4a51a2c,14,14),(0xb437cd6d2989a60ad4,14,49),(0x1e998acae6ac65ea712,14,50),(0x3e0c9998211683b770a,14,52),(0x14e61129343e79cd9bc,14,53),(0xf20811fd8af992b3c6,14,57),(0x284dd1b1a402f832b20,15,35),(0x1b433fc7247e431eb18,15,59),(0x4cc8d55eb5dad2878,15,60),(0x1afee74c837d0df3948,17,25),(0xb400ed64763c8e0800,17,56),(0x150dcf85324f6a2ad60,17,58),(0x7490d2feb3ff0901d4,18,18),(0x1bac8fba651090b1e8c,18,25),(0x2718f5bf65f22faf0c4,18,33),(0x3973d11e11f094c84,18,51),(0x5583dea5cf2b6c69e0,18,58),(0x22983a8d94ad051ebb2,18,60),(0xa07348008fd91df1e4,23,57),(0x27501718fbb0ecd6f84,24,24),(0x14258893fa9693c0eac,24,35),(0x483e82c33e04af2ddfc,24,53),(0x1a07b42f2b8b3eb82a0,24,61),(0x11633e70dbcbdbf8358,25,25),(0x37c6b22660827f0e108,25,26),(0x182908890b2bcbca524,25,31),(0xd1f41ade254f58307a,25,45),(0x27afe7af048230fdc9e,25,52),(0x1ffb2c2bec02cffb82a,25,53),(0x4f0f58013888755b99e,25,55),(0x6369d5afd77aac4cae4,25,57),(0x3ac38b08dc5aaba5716,25,58),(0xf9e6ecce2572fc1ba4,26,32),(0x26963fdfe446cab50c8,26,36),(0x978ac7c1ec4c9226396,26,59),(0x18f1811b80ec51dca40,28,36),(0x2849972d7c98e59840,30,35),(0x22b18be34cf780a466,31,42),(0x47e2ec1ba1d27ec808,31,47),(0x127014c8ea31c9fd116,31,51),(0x156e52dbc155fbe2ac6,31,56),(0xeca7f3964081a305f8,31,57),(0x162b6edc0694366f8d0,31,58),(0x39ab73fb2ff0131bca6,31,61),(0x1d9d3c492a579935768,32,33),(0x3f993a5504df1e8c202,32,55),(0x1544522997745ea80e,32,56),(0x3e39e40d173b6b6e20e,32,61),(0x47f34455a0d4fcf748,33,33),(0xf8110fcd165443c244,33,56),(0x21e3c31b7368f101aa2,33,58),(0xc63105056e0e7b480e,33,59),(0x5ec600dbb51c3a64de,35,38),(0x531579602fda15f198,35,41),(0x245a44d5f70876d5c,36,39),(0x18167f0c22588c2b28,38,53),(0x155574c507e997894,40,40),(0x12daa456482e453969,40,55),(0x15cc64cced2dd9962,40,60),(0x36516b6d5f4d15c6f4e,44,59),(0x1133c16b8baa3ef5001,44,60),(0x14768f2b67d5b2d6eb3,47,47),(0x1f40c681008f24c07d2,53,60),(0x540f90e595ac9528bc,54,60),(0x36516b6d5f4d15c6f4e,57,58),(0xa460e057a8b483247c,58,60),(0x1c714a56f9dbb6677f9,59,60)]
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
theorem conclusion : AffineWireTree.Solves t11708 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11708

namespace W113Vega13.C00.N11709
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11709
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11709.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0xad3fec6700,0x110201000111,[.raw 2 0x35fdfd5 21 0x12d02000405370535021f02190218020f020d0a0f]⟩,⟨2,0x38ff0ec6a6,0x110211000111,[.raw 2 0x35f5fd5 17 0x53c052d041f02190218020d0a0d012e02]⟩,⟨2,0x74cfa31470,0x112011000011,[.raw 2 0x35f5ff5 19 0x130020535053302210220021a0218020e0a0f]⟩,⟨2,0xf8f5cdc4a,0x112011000111,[.raw 2 0x35f5fd5 8 0x130020204012e02]⟩,⟨2,0x2299c4bc02,0x21011000011,[.raw 2 0x3f75ff5 19 0x139020704053505330a230421040f020e0a0d]⟩,⟨2,0xa8c842af0c,0x110101001020,[.raw 2 0x35ddf7f 21 0x13b0138013706053c052d041a02190218020d0a0d]⟩,⟨2,0x945f641ca,0x1001010111120,[.raw 2 0x1f7755f 17 0x53a0531061a0211020f0a0b0138020004]⟩,⟨2,0x7db99f7df0,0x1001210111100,[.raw 2 0x1f7755f 24 0x12a01290128012701261421141a461801af110138020004]⟩,⟨2,0x41d7e6ac42,0x1002100111100,[.raw 2 0x1fdf55f 19 0x535053302210220021a0218020e0a0f013002]⟩,⟨2,0xb654b0b228,0x1002110111100,[.raw 2 0x1fd755f 22 0x12a01290128012701261421141a461801af11013402]⟩,⟨2,0x2574137a30,0x1001010110121,[.raw 2 0x1f775dd 21 0x53c052d041a02190218020d0a0d013b0138013706]⟩,⟨2,0xf25767fba,0x1001010111021,[.raw 2 0x1f7757d 27 0x53b19380f370a2c012814240a231a1a0419020d140b3217012d02]⟩,⟨2,0x2406128bf6,0x1020110111100,[.raw 2 0x1fd755f 17 0x536052b0220021a0218040f0a0d013402]⟩,⟨2,0x1c171f2fda,0x120110111100,[.raw 2 0x37d755f 25 0x53c0537053102210220021a040f14070f11013b0139013306]⟩,⟨2,0x7ba66515e,0x1001011210010,[.raw 2 0x1f75df7 21 0x53a0531021a04190211020f0a0d013c013b013706]⟩,⟨2,0x5fcf057144,0x1021001000011,[.raw 2 0x1f7dff5 25 0x13b0139013306053c0537053102210220021a040f14070f11]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11709.length) := [(0x12578d5c0264,2,45),(0x6275cd1ffe,2,47),(0x1bb3447a27c8,4,35),(0x3be38e22198,7,7),(0x4c2f02353a4,7,31),(0x1a41ed741a,7,40),(0x6ba5237d63e,7,57),(0x10e62ba3e90,7,58),(0x45a779240a2,7,60),(0x2762520ccc,11,14),(0x125ab3013f4,11,57),(0x8ba7d5f49c,13,13),(0x3212fe1d58,13,18),(0x68eed64ec0,13,32),(0x80cb919058,13,33),(0x297446904,13,35),(0x3721406818,13,55),(0x17bcffdf952,13,57),(0xb1bad7af52,13,59),(0xdb1ad7bc570,14,35),(0x36d639e81fc,14,36),(0x17c36abc67a,14,56),(0x80989216c,15,25),(0x65149b0061c,15,35),(0x6d1394cdc2,15,59),(0x177e55c428,17,17),(0x8689b67b88,18,33),(0x3abbd66a64,18,59),(0x18bae1046,23,40),(0x2145d2a0464,24,24),(0x125ab3013f4,24,58),(0x5d5ba4f1d08,24,59),(0x1586e9928c,25,26),(0x55d5a90c00,25,32),(0x6527107cc,25,33),(0x731ec47e9f4,25,35),(0x1c60da887a,25,47),(0x32d0ccd1e00,25,51),(0x23358306226,25,52),(0x1651be98e92,25,53),(0x5f8c2c76f8,25,55),(0x18bae1046,25,57),(0x578b243c08,25,58),(0x5bb4bd185ec,26,35),(0x55e8f05b584,26,36),(0x9ca8312d700,31,35),(0xdd33286e08,31,36),(0x23b47a1de64,31,58),(0x716a068840,31,59),(0x10f2d069978,31,60),(0x71439932674,32,35),(0xa492b2c6a68,32,36),(0x8c7b552f6,32,40),(0x13ce08b1b40,32,44),(0x11e95bc2ae6,32,50),(0x8c418f54b2,32,51),(0x200c1fadbf6,32,53),(0x572cdde46e,32,54),(0x4e5d765d706,32,55),(0x128c8b447b2,32,56),(0x77a9719c5c,33,33),(0x2452ec20db0,33,35),(0x53f26e8e378,33,36),(0x12344dd6d06,33,56),(0x18a47ca436a,33,59),(0x143ad7e1a52,35,45),(0x125ab3013f4,35,47),(0x99a8b31c3e,35,60),(0xe7d7fd8904,36,49),(0x4cfd686e7,40,59),(0x226c450b12f,46,59),(0x97358c7207,56,59),(0x2d6090dc5b9,59,59)]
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
theorem conclusion : AffineWireTree.Solves t11709 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11709

namespace W113Vega13.C00.N11710
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11710
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11710.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x6add955,0x112011000011,[.raw 2 0x35f5ff5 19 0x130020535053302210220021a0218020e0a0f]⟩,⟨2,0x40ae3e8,0x110201000111,[.raw 2 0x35fdfd5 21 0x12d02000405370535021f02190218020f020d0a0f]⟩,⟨2,0x41ed7626,0x1001010110021,[.raw 2 0x1f775fd 25 0xa3b052c14240a23041a0219020e020d0a0b0f13012d020304]⟩,⟨2,0x100e49,0x1001210111100,[.raw 2 0x1f7755f 24 0x12a01290128012701261421141a461801af110136020b04]⟩,⟨2,0xeb683d9,0x112001000011,[.raw 2 0x35fdff5 22 0x13402012a01290128012701261421141a461801af11]⟩,⟨2,0x2a2123a1,0x1002100111100,[.raw 2 0x1fdf55f 19 0x535053302210220021a0218020e0a0f013002]⟩,⟨2,0x3575c52f,0x1001210111000,[.raw 2 0x1f7757f 21 0x5370535021f02190218020f020d0a0f012d020004]⟩,⟨2,0x371ef191,0x1112011000011,[.raw 2 0x15f5ff5 27 0x19381430192c01280a19081208101c0e080d0a0b73150137020204]⟩,⟨2,0x16145afc,0x120110111100,[.raw 2 0x37d755f 19 0x53b05300220021f021a040f0a0d0139020c04]⟩,⟨2,0x2e68fb76,0x110101001120,[.raw 2 0x35ddf5f 25 0x12d0203040a3b052c14240a23041a0219020e020d0a0b0f13]⟩,⟨2,0x10c2ef74,0x1112011000111,[.raw 2 0x15f5fd5 22 0x22a0128012701261421141a3c0e0a0d01af11013702]⟩,⟨2,0x35b35319,0x110101201100,[.raw 2 0x35ddf5f 38 0x53b4135012a0a24462332201a1f100e7d110a3b052c14240a23041a0219020e020d0a0b0f13]⟩,⟨2,0xa3055c0,0x110201000011,[.raw 2 0x35fdff5 24 0x136020b04012a01290128012701261421141a461801af11]⟩,⟨2,0x10dc6370,0x1021001000011,[.raw 2 0x1f7dff5 19 0x139020c04053b05300220021f021a040f0a0d]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11710.length) := [(0x9ffaae48,0,13),(0xe670ce0c,0,33),(0xe4c40dc6,2,26),(0xa4fc9eb,2,42),(0x36db58a18,6,53),(0x2d1fa2ca,7,40),(0x3655c0f9,7,44),(0x286c9ae86,7,54),(0x4eee9c34b,7,57),(0x5d1a2ce8,11,32),(0x1b41353b6,12,13),(0x6b28a6c0,12,33),(0x1e68b8cc,13,13),(0x99cb710,13,23),(0xf72d3640,13,35),(0x6746bf2,14,14),(0x15ffb9c,14,25),(0x4cbb0e92,14,31),(0x10ebe7ca6,14,35),(0x101cadd0,14,45),(0x2ca87cea,14,49),(0x2b3ff612,14,56),(0x8ad5afbd,14,59),(0x4f30ef48,15,24),(0x59a0de60,15,31),(0x3166930b6,15,35),(0x2c28b5f8,18,33),(0x63d1d9e2,24,24),(0x1c149e10,24,26),(0x31d88604,24,31),(0x1168efdca,24,35),(0x1cf8b7eb6,24,36),(0x66104f26,24,53),(0x2a4bccbb2,25,35),(0xfb90dde,25,53),(0x1bbb75649,25,59),(0x2138e474,26,26),(0xa61c7644,26,36),(0x21b8c6e0,31,31),(0xab2667e,31,32),(0x28b44e5b6,31,35),(0x6e499558,31,36),(0x239d075,31,38),(0x73386706,31,56),(0x6e65c6ec,31,58),(0x1aa1cf8d,31,59),(0x2fa2a788,32,32),(0x10720ea8,32,33),(0x2a7829f,32,40),(0x46b02e76,32,50),(0xc5730265,32,52),(0x753d44ea,32,54),(0x425bc187,32,56),(0xa33618c2,32,59),(0x1306b874,33,33),(0xf72d3640,33,36)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 56
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t11710 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11710

namespace W113Vega13.C00.N11712
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11712
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11712.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x308e8,0x1001010111201,[.raw 2 0x1f7757d 6 0x13502012d02]⟩,⟨2,0x19f8d,0x1002100111100,[.raw 2 0x1fdf55f 8 0x12e020204013002]⟩,⟨2,0x2435d,0x1000120111100,[.raw 2 0x1fdf55f 6 0x13402013002]⟩,⟨2,0x27677,0x112011000011,[.raw 2 0x35f5ff5 8 0x13002012e020204]⟩,⟨2,23947,0x112011000111,[.raw 2 0x35f5fd5 8 0x130020204012e02]⟩,⟨2,0x297b4,0x110201000110,[.raw 2 0x35fdfd7 12 0x12d0201350130012e022408]⟩,⟨2,60325,0x1001210111000,[.raw 2 0x1f7757f 10 0x12e020704012d020004]⟩,⟨2,38444,0x110101000210,[.raw 2 0x35ddff7 6 0x12d02013502]⟩,⟨2,10079,0x111021000011,[.raw 2 0x357dff5 6 0x13002013402]⟩,⟨2,4933,0x110211000110,[.raw 2 0x35f5fd7 10 0x12d020704012e020004]⟩,⟨2,40972,0x110211000111,[.raw 2 0x35f5fd5 10 0x1300224020206012e02]⟩,⟨2,36405,0x110211001111,[.raw 2 0x35f5f55 22 0x12a01290128012701261421461f141a01af11013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11712.length) := [(34620,0,0),(70745,0,1),(70772,0,2),(69858,0,3),(69350,0,4),(70106,0,5),(70094,0,6),(69417,0,7),(70141,0,8),(69719,0,9),(69893,0,10),(70186,0,11),(69857,0,12),(0x91fb3,0,13),(6606,0,40),(0x2b5fb,0,48),(0x2b9a8,0,49),(34593,1,1),(69352,1,2),(70232,1,3),(70640,1,4),(69994,1,5),(69653,1,6),(70726,1,7),(70013,1,8),(70566,1,9),(69992,1,10),(69911,1,11),(70266,1,12),(34563,2,2),(70359,2,3),(71038,2,4),(69829,2,5),(70201,2,6),(70423,2,7),(69809,2,8),(70303,2,9),(70074,2,10),(69912,2,11),(70625,2,12),(0x3d621,2,52),(34878,3,3),(69610,3,4),(70163,3,5),(70144,3,6),(69819,3,7),(70132,3,8),(69704,3,9),(70315,3,10),(69841,3,11),(69439,3,12),(0x3816c,3,13),(0x24d9f,3,32),(0x2dc82,3,33),(0x34bc60,3,35),(0x2cebb6,3,36),(0x26275,3,51),(0x4c5832,3,52),(34394,4,4),(70265,4,5),(69608,4,6),(69880,4,7),(70235,4,8),(69932,4,9),(69918,4,10),(0x42bc79,4,11),(69267,4,12),(0x7f25d,4,18),(0x1ea3c2,4,44),(34969,5,5),(70088,5,6),(70053,5,7),(69913,5,8),(70114,5,9),(69920,5,10),(70110,5,11),(70329,5,12),(34445,6,6),(70949,6,7),(70109,6,8),(71049,6,9),(69337,6,10),(70604,6,11),(70215,6,12),(34458,7,7),(70101,7,8),(69067,7,9),(70440,7,10),(69760,7,11),(69724,7,12),(0xdfc60,7,44),(34944,8,8),(70145,8,9),(69929,8,10),(70122,8,11),(70377,8,12),(34425,9,9),(70846,9,10),(69390,9,11),(69295,9,12),(0x59a7a,9,35),(34607,10,10),(70706,10,11),(70764,10,12),(34705,11,11),(69486,11,12),(0x19960,11,13),(0x7a88b,11,15),(0x7532c7,11,35),(0x504c5,11,36),(0x58a45b,11,47),(0x2586a,11,48),(34328,12,12),(40886,12,25),(0xc7138,12,49),(30526,13,18),(41607,13,33),(0x15db20,13,35),(0x37592,13,36),(0x2c015,13,44),(89932,14,31),(0x88f36,14,34),(0x10af2a,14,35),(0x3c6ab,14,36),(0x4036d,14,44),(20944,15,31),(43125,22,35),(78867,23,51),(0x2bfe4,25,32),(0x449b6,25,44),(0xc676c,25,51),(0xe4d3d,26,35),(9502,26,52),(0x7f269,28,35),(0x81ad7,30,35),(0x990d1,31,35),(0x2f6ca,31,36),(59533,31,44),(35266,31,51),(26327,31,52),(0xcee7e,32,36),(0x4eee1,32,44),(0xc6026,32,46),(0x61ab9,32,50),(60667,33,33),(0xb3dfc,33,35),(0x847a9,33,36),(0x3bcd9d,34,52),(24986,35,38),(0x27f437,35,49),(0x1227c0,36,49),(0x218598,36,53),(0xc849e,44,47),(0xc0f7f,44,49),(0x1bf6e,44,52),(0xbc10a,44,53),(0x119e56,47,49),(0x3b18d,47,50),(0x2ee8d3,47,52),(22810,49,50),(0x262dd,49,51),(0x1afa69,51,53),(0xe273c,52,53),(0xb8a5f,53,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1390,![21,-26,0,-13,-11,11,-20,27,11,5,18,-16,-40]),(796,![23,-16,-31,5,40,-5,32,-7,-5,-19,24,-24,5]),(25252,![4,3,2,-1,2,-1,-4,0,-1,-2,1,1,1]),(0x1aadd,![0,0,2,0,2,0,-1,-2,0,2,-2,-4,0]),(2936,![22,-26,-25,17,22,-7,-27,35,-7,40,-25,18,35])]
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
theorem conclusion : AffineWireTree.Solves t11712 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11712

namespace W113Vega13.C00.N11713
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11713
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11713.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0xa59526e396,0x112011000111,[.raw 2 0x35f5fd5 8 0x130020204012e02]⟩,⟨2,0x5dd784dbfa,0x110201000111,[.raw 2 0x35fdfd5 10 0x12d020004012e020704]⟩,⟨2,0x8e954d6652,0x112011000011,[.raw 2 0x35f5ff5 8 0x13002012e020204]⟩,⟨2,0x78ebdcc77e,0x1001010111120,[.raw 2 0x1f7755f 31 0xf350f341e310f2f0a2e052c0a230220201a0811060f020d3c190135020004]⟩,⟨2,0xb0f36774ac,0x1001010111121,[.raw 2 0x1f7755d 20 0x12a012901280127012614215a1a01af0f013502]⟩,⟨2,0x666f843f3c,0x1002100111100,[.raw 2 0x1fdf55f 8 0x12e020204013002]⟩,⟨2,0xe79e3d143a,0x110201000011,[.raw 2 0x35fdff5 24 0x135020004012a01290128012701261421141a461801af11]⟩,⟨2,0xe840d1cffe,0x111021000011,[.raw 2 0x357dff5 6 0x13002013402]⟩,⟨2,0xa05e7a026,0x110201001111,[.raw 2 0x35fdf55 12 0x12d02030200060133020704]⟩,⟨2,0x565090afd0,0x110211001110,[.raw 2 0x35f5f57 21 0x1e341e31052d01270a210c1f0a033c0f0133020004]⟩,⟨2,0x187725b064,0x110211001111,[.raw 2 0x35f5f55 22 0x12a01290128012701261421461f141a01af11013302]⟩,⟨2,0x14d1699ac76,0x1000120111100,[.raw 2 0x1fdf55f 6 0x13402013002]⟩,⟨2,0x10802afe946,0x1001210111000,[.raw 2 0x1f7757f 10 0x12e020704012d020004]⟩,⟨2,0x5602c3f7be,0x1001210111001,[.raw 2 0x1f7757d 10 0x12e0207020006012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11713.length) := [(0x55b7b6ef718,0,0),(0x110f731bbdc,0,15),(0x186efda9f2c,0,27),(0x13e4b6d98240,0,48),(0x35ed09e5d78e,2,53),(0x7e20b21bb88,3,3),(0xbc4fb1a074,3,17),(0x11ffda63074,3,18),(0x20010974ac,4,18),(0x12c0ea7273c,7,31),(0xb617362c1b0,7,44),(0x34a50fb93aa,7,47),(0x7360dd29ac,12,13),(0x89fd270b244,12,33),(0x3b6ceb86b8,13,13),(0x1a3a204432c,13,18),(0xc3522d221bc,13,35),(0x4db87b8b43a,13,44),(0x8119e1b960,14,14),(0xffbb878bac,14,26),(0xa321a4c4220,14,35),(0x1c0d7277cc2,14,49),(0x6139570626,14,50),(0x2166b35080,15,31),(0xea495f08e6,15,52),(0x926b028f4,17,25),(0x2f383e97f8,18,25),(0x11f3fabcd54,18,32),(0x1f469fad70,20,52),(0x4dcef4f58,21,35),(0x16007635494,22,35),(0x4f95546c122,22,52),(0xbcc26a52,23,40),(0x8ced54e24e,23,44),(0x2c863162b30,24,24),(0x54ebe9de60,24,44),(0x31d241976e,24,47),(0x18723bcac2c,24,52),(0x108235ae98,25,32),(0xf8fca978,25,33),(0x6d666d8695c,25,46),(0x3271465223a,25,51),(0xc7390ebc64c,26,35),(0x3bb482967e,26,47),(0x2b766079cdc,27,35),(0xabfbdb80c04,30,35),(0x226ed86480,31,31),(0x1040f8ba164,31,34),(0x27e63b77d8c,31,35),(0x113ab80581c,31,47),(0x13dca1f5226,31,48),(0x2c839cbf044,32,35),(0x1a69ef7dc,32,40),(0x27ce65b3582,32,44),(0x5ce35fa6c80,32,51),(0x2e42f378ef6,32,52),(0xf0ad0da0e,32,53),(0x23739261948,33,33),(0xcc269fc3180,33,35),(0x195ef6fd138,33,36),(0x1f96de13c10,33,51),(0x60bb7ac1e58,33,52),(0x2f27e5da232,33,53),(0xacb793ebde,35,38),(0x4a54a4219a,35,40),(0xef7a459ee,35,42),(0x3b9d4e1fee,38,52),(0x1cfe50cbd9,39,52),(0x28ef5aad85,40,49),(0x160515435c3,44,49),(0x90768a3dae5,44,52),(0x90d72d111a8,47,48),(0x249b76d963f,49,52),(0xae47d2a6da1,49,53)]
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
theorem conclusion : AffineWireTree.Solves t11713 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11713

namespace W113Vega13.C00
open QuadraticCertificate FlatCases
theorem solve11713 : AffineWireTree.Solves t11713 goal := N11713.conclusion
theorem solve11712 : AffineWireTree.Solves t11712 goal := N11712.conclusion
theorem solve11711 : AffineWireTree.Solves t11711 goal := AffineWireTree.combine t11711 l11711 goal solve11712 solve11713
theorem solve11710 : AffineWireTree.Solves t11710 goal := N11710.conclusion
theorem solve11709 : AffineWireTree.Solves t11709 goal := N11709.conclusion
theorem solve11708 : AffineWireTree.Solves t11708 goal := N11708.conclusion
theorem solve11707 : AffineWireTree.Solves t11707 goal := N11707.conclusion
theorem solve11706 : AffineWireTree.Solves t11706 goal := AffineWireTree.combine t11706 l11706 goal solve11707 solve11708
theorem solve11705 : AffineWireTree.Solves t11705 goal := AffineWireTree.combine t11705 l11705 goal solve11706 solve11709
theorem solve11704 : AffineWireTree.Solves t11704 goal := AffineWireTree.combine t11704 l11704 goal solve11705 solve11710
theorem solve11703 : AffineWireTree.Solves t11703 goal := N11703.conclusion
theorem solve11702 : AffineWireTree.Solves t11702 goal := N11702.conclusion
theorem solve11701 : AffineWireTree.Solves t11701 goal := N11701.conclusion
theorem solve11700 : AffineWireTree.Solves t11700 goal := AffineWireTree.combine t11700 l11700 goal solve11701 solve11702
theorem solve11699 : AffineWireTree.Solves t11699 goal := AffineWireTree.combine t11699 l11699 goal solve11700 solve11703
theorem solve11698 : AffineWireTree.Solves t11698 goal := N11698.conclusion
theorem solve11697 : AffineWireTree.Solves t11697 goal := N11697.conclusion
theorem solve11696 : AffineWireTree.Solves t11696 goal := AffineWireTree.combine t11696 l11696 goal solve11697 solve11698
theorem solve11695 : AffineWireTree.Solves t11695 goal := N11695.conclusion
theorem solve11694 : AffineWireTree.Solves t11694 goal := AffineWireTree.combine t11694 l11694 goal solve11695 solve11696
theorem solve11693 : AffineWireTree.Solves t11693 goal := AffineWireTree.combine t11693 l11693 goal solve11694 solve11699
theorem solve11692 : AffineWireTree.Solves t11692 goal := AffineWireTree.combine t11692 l11692 goal solve11693 solve11704
theorem solve11691 : AffineWireTree.Solves t11691 goal := N11691.conclusion
theorem solve11690 : AffineWireTree.Solves t11690 goal := N11690.conclusion
theorem solve11689 : AffineWireTree.Solves t11689 goal := N11689.conclusion
theorem solve11688 : AffineWireTree.Solves t11688 goal := N11688.conclusion
theorem solve11687 : AffineWireTree.Solves t11687 goal := AffineWireTree.combine t11687 l11687 goal solve11688 solve11689
theorem solve11686 : AffineWireTree.Solves t11686 goal := AffineWireTree.combine t11686 l11686 goal solve11687 solve11690
theorem solve11685 : AffineWireTree.Solves t11685 goal := AffineWireTree.combine t11685 l11685 goal solve11686 solve11691
theorem solve11684 : AffineWireTree.Solves t11684 goal := AffineWireTree.combine t11684 l11684 goal solve11685 solve11692
theorem solve11683 : AffineWireTree.Solves t11683 goal := N11683.conclusion
theorem solve11682 : AffineWireTree.Solves t11682 goal := N11682.conclusion
theorem solve11681 : AffineWireTree.Solves t11681 goal := N11681.conclusion
theorem solve11680 : AffineWireTree.Solves t11680 goal := N11680.conclusion
theorem solve11679 : AffineWireTree.Solves t11679 goal := AffineWireTree.combine t11679 l11679 goal solve11680 solve11681
theorem solve11678 : AffineWireTree.Solves t11678 goal := N11678.conclusion
theorem solve11677 : AffineWireTree.Solves t11677 goal := AffineWireTree.combine t11677 l11677 goal solve11678 solve11679
theorem solve11676 : AffineWireTree.Solves t11676 goal := AffineWireTree.combine t11676 l11676 goal solve11677 solve11682
theorem solve11675 : AffineWireTree.Solves t11675 goal := AffineWireTree.combine t11675 l11675 goal solve11676 solve11683
theorem solve11674 : AffineWireTree.Solves t11674 goal := N11674.conclusion
theorem solve11673 : AffineWireTree.Solves t11673 goal := AffineWireTree.combine t11673 l11673 goal solve11674 solve11675
theorem solve11672 : AffineWireTree.Solves t11672 goal := AffineWireTree.combine t11672 l11672 goal solve11673 solve11684
theorem solve11671 : AffineWireTree.Solves t11671 goal := N11671.conclusion
theorem solve11670 : AffineWireTree.Solves t11670 goal := AffineWireTree.combine t11670 l11670 goal solve11671 solve11672
theorem solve11669 : AffineWireTree.Solves t11669 goal := N11669.conclusion
theorem solve11668 : AffineWireTree.Solves t11668 goal := N11668.conclusion
theorem solve11667 : AffineWireTree.Solves t11667 goal := N11667.conclusion
theorem solve11666 : AffineWireTree.Solves t11666 goal := AffineWireTree.combine t11666 l11666 goal solve11667 solve11668
theorem solve11665 : AffineWireTree.Solves t11665 goal := AffineWireTree.combine t11665 l11665 goal solve11666 solve11669
theorem solve11664 : AffineWireTree.Solves t11664 goal := AffineWireTree.combine t11664 l11664 goal solve11665 solve11670
theorem solve11663 : AffineWireTree.Solves t11663 goal := N11663.conclusion
theorem solve11662 : AffineWireTree.Solves t11662 goal := AffineWireTree.combine t11662 l11662 goal solve11663 solve11664
theorem solve11661 : AffineWireTree.Solves t11661 goal := AffineWireTree.combine t11661 l11661 goal solve11662 solve11711
theorem solve11660 : AffineWireTree.Solves t11660 goal := N11660.conclusion
theorem solve11659 : AffineWireTree.Solves t11659 goal := N11659.conclusion
theorem solve11658 : AffineWireTree.Solves t11658 goal := N11658.conclusion
theorem solve11657 : AffineWireTree.Solves t11657 goal := AffineWireTree.combine t11657 l11657 goal solve11658 solve11659
theorem solve11656 : AffineWireTree.Solves t11656 goal := AffineWireTree.combine t11656 l11656 goal solve11657 solve11660
theorem solve11655 : AffineWireTree.Solves t11655 goal := N11655.conclusion
theorem solve11654 : AffineWireTree.Solves t11654 goal := AffineWireTree.combine t11654 l11654 goal solve11655 solve11656
theorem solve11653 : AffineWireTree.Solves t11653 goal := N11653.conclusion
theorem solve11652 : AffineWireTree.Solves t11652 goal := N11652.conclusion
theorem solve11651 : AffineWireTree.Solves t11651 goal := AffineWireTree.combine t11651 l11651 goal solve11652 solve11653
theorem solve11650 : AffineWireTree.Solves t11650 goal := N11650.conclusion
theorem solve11649 : AffineWireTree.Solves t11649 goal := AffineWireTree.combine t11649 l11649 goal solve11650 solve11651
theorem solve11648 : AffineWireTree.Solves t11648 goal := AffineWireTree.combine t11648 l11648 goal solve11649 solve11654
theorem solve11647 : AffineWireTree.Solves t11647 goal := AffineWireTree.combine t11647 l11647 goal solve11648 solve11661
theorem solve11646 : AffineWireTree.Solves t11646 goal := N11646.conclusion
theorem solve11645 : AffineWireTree.Solves t11645 goal := N11645.conclusion
theorem solve11644 : AffineWireTree.Solves t11644 goal := N11644.conclusion
theorem solve11643 : AffineWireTree.Solves t11643 goal := AffineWireTree.combine t11643 l11643 goal solve11644 solve11645
theorem solve11642 : AffineWireTree.Solves t11642 goal := AffineWireTree.combine t11642 l11642 goal solve11643 solve11646
theorem solve11641 : AffineWireTree.Solves t11641 goal := N11641.conclusion
theorem solve11640 : AffineWireTree.Solves t11640 goal := AffineWireTree.combine t11640 l11640 goal solve11641 solve11642
theorem solve11639 : AffineWireTree.Solves t11639 goal := AffineWireTree.combine t11639 l11639 goal solve11640 solve11647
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

theorem solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H4_R1_H4_R1.H2 := by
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
    have v10833 : Valid t10833 x := by
      refine push_valid 38 t8833 ⟨negLinear l8833, true⟩ x v8833 ?_
      change 0 < evalLinear (negLinear l8833) x
      rw [evalLinear_neg, e8833]
      exact neg_pos.mpr (hneg 4793 (by decide))
    have e10833 : evalLinear l10833 x = signedMass w 3271 := eval_mask w 3271 l10833 (by decide +kernel)
    have v11409 : Valid t11409 x := by
      refine push_valid 38 t10833 ⟨negLinear l10833, true⟩ x v10833 ?_
      change 0 < evalLinear (negLinear l10833) x
      rw [evalLinear_neg, e10833]
      exact neg_pos.mpr (hneg 3271 (by decide))
    have e11409 : evalLinear l11409 x = signedMass w 6841 := eval_mask w 6841 l11409 (by decide +kernel)
    have v11551 : Valid t11551 x := by
      refine push_valid 38 t11409 ⟨negLinear l11409, true⟩ x v11409 ?_
      change 0 < evalLinear (negLinear l11409) x
      rw [evalLinear_neg, e11409]
      exact neg_pos.mpr (hneg 6841 (by decide))
    have e11551 : evalLinear l11551 x = signedMass w 4412 := eval_mask w 4412 l11551 (by decide +kernel)
    have v11569 : Valid t11569 x := by
      refine push_valid 38 t11551 ⟨negLinear l11551, true⟩ x v11551 ?_
      change 0 < evalLinear (negLinear l11551) x
      rw [evalLinear_neg, e11551]
      exact neg_pos.mpr (hneg 4412 (by decide))
    have e11569 : evalLinear l11569 x = signedMass w 4413 := eval_mask w 4413 l11569 (by decide +kernel)
    have v11639 : Valid t11639 x := by
      refine push_valid 38 t11569 ⟨negLinear l11569, true⟩ x v11569 ?_
      change 0 < evalLinear (negLinear l11569) x
      rw [evalLinear_neg, e11569]
      exact neg_pos.mpr (hneg 4413 (by decide))
    exact solve11639 x (fun j => hw.nonneg _) (weights_mass w hw) v11639
  obtain ⟨s, h0, hm, he⟩ := hs
  refine ⟨s, h0, hm, ?_⟩
  rw [quadratic_eq_classical] at he
  exact he
end W113Vega13.PhysicalCase

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H4_R1_H4_R1.H2 := W113Vega13.PhysicalCase.solution
