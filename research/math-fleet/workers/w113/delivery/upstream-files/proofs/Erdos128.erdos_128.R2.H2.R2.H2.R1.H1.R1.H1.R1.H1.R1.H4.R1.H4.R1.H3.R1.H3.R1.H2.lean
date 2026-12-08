import OMAReductions.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1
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
def t11714 := AffineClosure.negative t8832 l8832
def l11714 : Linear 13 := ![-1,-1,-1,1,1,1,-1,-1,1,1,-1,-1,1]
def t12104 := AffineClosure.negative t11714 l11714
def l12104 : Linear 13 := ![-1,-1,-1,1,1,-1,1,-1,1,-1,1,1,1]
def t12105 := AffineClosure.positive t12104 l12104
def l12105 : Linear 13 := ![1,-1,-1,1,1,1,-1,-1,1,1,-1,-1,1]
def t14847 := AffineClosure.negative t12105 l12105
def l14847 : Linear 13 := ![1,1,1,1,-1,-1,1,-1,1,-1,1,1,-1]
def t14848 := AffineClosure.positive t14847 l14847
def l14848 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,1]
def t14849 := AffineClosure.positive t14848 l14848
def l14849 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,-1,1,1,-1]
def t15097 := AffineClosure.negative t14849 l14849
def l15097 : Linear 13 := ![-1,1,1,-1,-1,-1,-1,1,1,-1,1,1,-1]
def t15098 := AffineClosure.positive t15097 l15097
def l15098 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,-1,1]
def t15099 := AffineClosure.positive t15098 l15098
def l15099 : Linear 13 := ![-1,1,1,-1,-1,-1,1,-1,1,-1,1,1,-1]
def t15100 := AffineClosure.positive t15099 l15099
def l15100 : Linear 13 := ![1,-1,1,1,-1,-1,1,-1,1,-1,1,1,-1]
def t15101 := AffineClosure.positive t15100 l15100
def l15101 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,-1]
def t15102 := AffineClosure.positive t15101 l15101
def t15103 := AffineClosure.negative t15101 l15101
def t15104 := AffineClosure.negative t15100 l15100
def l15104 : Linear 13 := ![-1,-1,1,-1,1,1,-1,1,-1,1,-1,-1,1]
def t15105 := AffineClosure.positive t15104 l15104
def t15106 := AffineClosure.negative t15104 l15104
def t15107 := AffineClosure.negative t15099 l15099
def t15108 := AffineClosure.negative t15098 l15098
def l15108 : Linear 13 := ![-1,-1,1,-1,1,1,-1,1,-1,1,-1,-1,1]
def t15109 := AffineClosure.positive t15108 l15108
def l15109 : Linear 13 := ![-1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,1]
def t15110 := AffineClosure.positive t15109 l15109
def l15110 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t15111 := AffineClosure.positive t15110 l15110
def t15112 := AffineClosure.negative t15110 l15110
def l15112 : Linear 13 := ![-1,1,1,-1,-1,-1,1,-1,1,-1,1,1,-1]
def t15113 := AffineClosure.positive t15112 l15112
def t15114 := AffineClosure.negative t15112 l15112
def t15115 := AffineClosure.negative t15109 l15109
def l15115 : Linear 13 := ![-1,1,1,-1,-1,-1,1,-1,1,-1,1,1,-1]
def t15116 := AffineClosure.positive t15115 l15115
def t15117 := AffineClosure.negative t15115 l15115
def t15118 := AffineClosure.negative t15108 l15108
def l15118 : Linear 13 := ![-1,1,1,-1,-1,-1,1,-1,1,-1,1,1,-1]
def t15119 := AffineClosure.positive t15118 l15118
def l15119 : Linear 13 := ![1,1,-1,-1,-1,-1,1,1,-1,1,1,-1,-1]
def t15120 := AffineClosure.positive t15119 l15119
def t15121 := AffineClosure.negative t15119 l15119
def l15121 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,-1,-1,1]
def t15122 := AffineClosure.positive t15121 l15121
def t15123 := AffineClosure.negative t15121 l15121
def l15123 : Linear 13 := ![-1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,1]
def t15124 := AffineClosure.positive t15123 l15123
def l15124 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,-1,1]
def t15125 := AffineClosure.positive t15124 l15124
def t15126 := AffineClosure.negative t15124 l15124
def l15126 : Linear 13 := ![1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t15127 := AffineClosure.positive t15126 l15126
def t15128 := AffineClosure.negative t15126 l15126
def t15129 := AffineClosure.negative t15123 l15123
def t15130 := AffineClosure.negative t15118 l15118
def t15131 := AffineClosure.negative t15097 l15097
def l15131 : Linear 13 := ![-1,1,1,-1,-1,-1,1,-1,1,-1,1,1,-1]
def t15132 := AffineClosure.positive t15131 l15131
def l15132 : Linear 13 := ![1,1,-1,-1,-1,-1,1,1,-1,1,-1,1,1]
def t15133 := AffineClosure.positive t15132 l15132
def l15133 : Linear 13 := ![-1,-1,1,-1,1,-1,-1,1,1,-1,-1,1,1]
def t15134 := AffineClosure.positive t15133 l15133
def l15134 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,-1,1]
def t15135 := AffineClosure.positive t15134 l15134
def t15136 := AffineClosure.negative t15134 l15134
def l15136 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,-1,1,1,-1,1]
def t15137 := AffineClosure.positive t15136 l15136
def t15138 := AffineClosure.negative t15136 l15136
def t15139 := AffineClosure.negative t15133 l15133
def l15139 : Linear 13 := ![-1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,1]
def t15140 := AffineClosure.positive t15139 l15139
def l15140 : Linear 13 := ![1,1,-1,-1,-1,-1,1,1,-1,1,1,-1,-1]
def t15141 := AffineClosure.positive t15140 l15140
def t15142 := AffineClosure.negative t15140 l15140
def l15142 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,1,-1,1,1,-1]
def t15143 := AffineClosure.positive t15142 l15142
def l15143 : Linear 13 := ![1,1,-1,-1,-1,-1,1,-1,1,-1,1,1,-1]
def t15144 := AffineClosure.positive t15143 l15143
def t15145 := AffineClosure.negative t15143 l15143
def t15146 := AffineClosure.negative t15142 l15142
def l15146 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t15147 := AffineClosure.positive t15146 l15146
def t15148 := AffineClosure.negative t15146 l15146
def t15149 := AffineClosure.negative t15139 l15139
def l15149 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,1,-1,1,1,-1]
def t15150 := AffineClosure.positive t15149 l15149
def l15150 : Linear 13 := ![-1,1,-1,-1,1,-1,1,-1,-1,1,1,1,-1]
def t15151 := AffineClosure.positive t15150 l15150
def t15152 := AffineClosure.negative t15150 l15150
def l15152 : Linear 13 := ![1,1,-1,-1,-1,-1,1,-1,1,-1,1,1,-1]
def t15153 := AffineClosure.positive t15152 l15152
def t15154 := AffineClosure.negative t15152 l15152
def t15155 := AffineClosure.negative t15149 l15149
def l15155 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,1]
def t15156 := AffineClosure.positive t15155 l15155
def t15157 := AffineClosure.negative t15155 l15155
def l15157 : Linear 13 := ![1,1,-1,-1,-1,-1,1,-1,1,-1,1,1,-1]
def t15158 := AffineClosure.positive t15157 l15157
def t15159 := AffineClosure.negative t15157 l15157
def t15160 := AffineClosure.negative t15132 l15132
def l15160 : Linear 13 := ![-1,-1,1,-1,1,1,-1,-1,1,-1,-1,-1,1]
def t15161 := AffineClosure.positive t15160 l15160
def l15161 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,1,-1,1,1,-1]
def t15162 := AffineClosure.positive t15161 l15161
def l15162 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,-1,1]
def t15163 := AffineClosure.positive t15162 l15162
def t15164 := AffineClosure.negative t15162 l15162
def l15164 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,-1,1]
def t15165 := AffineClosure.positive t15164 l15164
def t15166 := AffineClosure.negative t15164 l15164
def l15166 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,1]
def t15167 := AffineClosure.positive t15166 l15166
def t15168 := AffineClosure.negative t15166 l15166
def t15169 := AffineClosure.negative t15161 l15161
def l15169 : Linear 13 := ![1,1,1,-1,-1,-1,1,-1,-1,-1,1,1,-1]
def t15170 := AffineClosure.positive t15169 l15169
def t15171 := AffineClosure.negative t15169 l15169
def l15171 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,1,-1,1,1,-1]
def t15172 := AffineClosure.positive t15171 l15171
def l15172 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,-1,1]
def t15173 := AffineClosure.positive t15172 l15172
def t15174 := AffineClosure.negative t15172 l15172
def l15174 : Linear 13 := ![1,-1,1,-1,1,1,-1,1,-1,-1,-1,-1,1]
def t15175 := AffineClosure.positive t15174 l15174
def t15176 := AffineClosure.negative t15174 l15174
def t15177 := AffineClosure.negative t15171 l15171
def l15177 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,-1,-1,1]
def t15178 := AffineClosure.positive t15177 l15177
def t15179 := AffineClosure.negative t15177 l15177
def t15180 := AffineClosure.negative t15160 l15160
def l15180 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,-1,1]
def t15181 := AffineClosure.positive t15180 l15180
def l15181 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,-1,1]
def t15182 := AffineClosure.positive t15181 l15181
def t15183 := AffineClosure.negative t15181 l15181
def t15184 := AffineClosure.negative t15180 l15180
def l15184 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,-1,1,1]
def t15185 := AffineClosure.positive t15184 l15184
def l15185 : Linear 13 := ![-1,1,-1,-1,1,-1,1,1,-1,1,1,-1,-1]
def t15186 := AffineClosure.positive t15185 l15185
def l15186 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,-1,-1,1]
def t15187 := AffineClosure.positive t15186 l15186
def t15188 := AffineClosure.negative t15186 l15186
def t15189 := AffineClosure.negative t15185 l15185
def l15189 : Linear 13 := ![-1,1,-1,1,1,1,-1,1,-1,1,-1,-1,1]
def t15190 := AffineClosure.positive t15189 l15189
def t15191 := AffineClosure.negative t15189 l15189
def t15192 := AffineClosure.negative t15184 l15184
def l15192 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t15193 := AffineClosure.positive t15192 l15192
def t15194 := AffineClosure.negative t15192 l15192
def t15195 := AffineClosure.negative t15131 l15131
end W113Vega13.C00

namespace W113Vega13.C00.N15102
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15102
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15102.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 7 → CachedRows.Data := ![⟨2,0x82651cd73cbff0d0980,0x1001010100120,[.raw 2 0x1f777df 21 0x132020537052e14240a230221061d021928031411]⟩,⟨2,0x24eaf7fcef4435ad382,0x1001010100210,[.raw 2 0x1f777f7 8 0x132020136020404]⟩,⟨2,0x84a733bcbc6bd5f4b90,0x1001010101120,[.raw 2 0x1f7775f 21 0x1320203040537052e14240a230221061d0219140f]⟩,⟨2,0x375bbf94c449fc94dbc,0x110101011021,[.raw 2 0x35ddd7d 21 0x537052e14240a230221061d021928031411013202]⟩,⟨2,0x9f7516b45b5e7305f16,0x1010010001211,[.raw 2 0x1df7f75 8 0x13402012c020904]⟩,⟨2,0x55ce0461c5b73b19b8a,0x110101001201,[.raw 2 0x35ddf7d 8 0x136020132020404]⟩,⟨2,0xadefa2f9d99edea5b4,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15102.length) := [(0x28cb7000e4638be759e0,3,24),(0x1a50cfe4df42cfb7a00,3,38),(0x75bddaabb323ff57b58,3,40),(0x3ed56864a78c40f7c6a,13,46),(0x1c44aefb01d8464a698,13,51),(0x4bb3733c3c2ac1f9d04,14,25),(0x37884bcf57b5f46507e8,14,36),(0x825eb56053787abfea4,14,55),(0x8d5709ef4c01565fa2e,15,47),(0x8540cacb1099b36ddd0,16,44),(0x6df76a0ab30b706f9ce,16,47),(0xc46a52ea1d5fbc5970e,16,55),(0x42522492e31fe6e00f8,18,24),(0x44ed15733962652d6c,18,25),(0x2b756e9a12eb0260e88,18,29),(0x8f25d203d4b38c39a2,18,40),(0xa171294421464ef74,18,43),(0x443c44d1471811de06a,18,44),(0x23bbf43dbffa7d32046c,18,46),(0x439ad3a802f6cb8f0f6,18,49),(0x22255a843412216ec318,18,50),(0xe78d8fa7cde77503e12,18,55),(0x4dd237937a155e05e3c,19,25),(0xd90fa83335a5d09971c,19,46),(0x503b3876980c00f1d4,19,55),(0xefe330713c9c3f336e8,21,36),(0xbbe99527671e7b3ed2,22,40),(0x379a4393d9b82882290,23,25),(0x5cc7a4cc9c3158459f0,23,29),(0x1507ef56984f7273750,23,36),(0x11a71a943cb56436b92,23,44),(0x6a2cac6e6ef9e3caabe,23,54),(0xa179685557d9afe597a,23,55),(0x4fef07daa956d86c6d4,24,24),(0x13600e36b93580f566e0,24,25),(0xac9c731e8dea995e294,24,30),(0x4ca1dd2d8f377d3709dc,24,34),(0x212070c439d20040a420,24,36),(0x2f3574ad9d9beaacfe9a,24,46),(0x101a3703555f93104198,24,51),(0x25987f7cfa158961064,25,25),(0x9819515f8511167d50,25,29),(0xbd52cbd52a6fc39b40,25,42),(0x4cf4cd161ba8d510dba,25,44),(0x7142f276ede738e15e8,25,49),(0x10befd23ed708492bcf6,25,55),(0x2f79952b5209d08e8ec,26,44),(0x12a4a2c55256adb8fbf8,26,46),(0x103806a079cc2b776b94,26,50),(0x20037b17e9c8a8a23f9e,26,55),(0x17daf63346098b33472,28,40),(0x6d46a5941fca6ba590e,28,47),(0x2fc27af536abd50ffcf2,28,50),(0x8757a6969b200c0ef4a,28,54),(0x6c026eac680974799e0,29,29),(0x9842e92a5517edcd7a,29,40),(0x10e0614af0417a3300b0,29,46),(0xe5234cdadb1fc93049a,29,47),(0x1f830e50f8d6cc2a57cc,29,51),(0x6fb064b812d38e0b1f6,30,54),(0x39f4e9db35230f868de,31,43),(0x26e804226869817fc334,31,46),(0x4642994688b2a955792,31,55),(0x32722aef2f09f4325d2,32,44),(0x779f580dbe38feba3c0,32,47),(0x119781cf4088e064502,33,46),(0x432357f0ba4e471280,35,38),(0xf26a5dc498b30a839c,35,40),(0xcb1e060b6acae4cac0,35,42),(0x3a05d30f6c9ea0e06988,35,54),(0x2f515ba89e3a46481d6,36,49),(0x6cd01e883c5b4e2f2f5a,36,54),(0x1bc8fb0a629391d1053,38,47),(0x79bb45f86e2a59058,39,40),(0x5acefc556b5db35a558,39,50),(0x5da5b5bc7b55dd9e5b,39,55),(0x5ebfd2746d86b28073,40,43),(0xca62da7af5fcb42911,40,50),(0xaaffeb62132b2471dd,40,54),(0x6567f6ec5eadc20e40,41,47),(0x1fc2ffbb53959f8d3e4,42,55),(0x934fb8fe667366f7e4c,44,46),(0xf78d384627871dcfc9,52,54),(0x1c84cab4f42181952a51,52,55),(0x3062220555d2de5e7bb,54,54)]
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
theorem conclusion : AffineWireTree.Solves t15102 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15102

namespace W113Vega13.C00.N15103
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15103
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15103.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 3 → CachedRows.Data := ![⟨2,0x69290,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013702]⟩,⟨2,0x57841,0x1001010100210,[.raw 2 0x1f777f7 8 0x132020136020404]⟩,⟨2,0x3376f,0x1010010001211,[.raw 2 0x1df7f75 8 0x13402012c020904]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15103.length) := [(25193,0,0),(48720,0,1),(48930,0,2),(48787,0,3),(48643,0,4),(50045,0,5),(49183,0,6),(49911,0,7),(48865,0,8),(48712,0,9),(49458,0,10),(49165,0,11),(48313,0,12),(0x6b7fe,0,25),(66328,0,40),(0x3bc80c,0,51),(0x2482ed,0,52),(24479,1,1),(49126,1,2),(49553,1,3),(49349,1,4),(48947,1,5),(49141,1,6),(49191,1,7),(49377,1,8),(49422,1,9),(49386,1,10),(48737,1,11),(49001,1,12),(24646,2,2),(49282,2,3),(49838,2,4),(48771,2,5),(49193,2,6),(49158,2,7),(49467,2,8),(49027,2,9),(49234,2,10),(48726,2,11),(48982,2,12),(24531,3,3),(49197,3,4),(48797,3,5),(49112,3,6),(48707,3,7),(49157,3,8),(49262,3,9),(48909,3,10),(49357,3,11),(49537,3,12),(0x1193e9,3,13),(0x719b2,3,24),(0x1cd48f,3,44),(0x30bda8,3,46),(0x458daa,3,49),(26080,3,52),(25349,4,4),(48355,4,5),(49176,4,6),(49004,4,7),(49422,4,8),(48331,4,9),(48662,4,10),(48703,4,11),(49476,4,12),(0x3e0e3f,4,52),(24914,5,5),(49126,5,6),(49394,5,7),(48865,5,8),(49138,5,9),(49199,5,10),(49653,5,11),(49012,5,12),(24569,6,6),(49072,6,7),(49102,6,8),(49013,6,9),(48995,6,10),(49336,6,11),(49352,6,12),(24532,7,7),(48959,7,8),(48667,7,9),(48728,7,10),(49864,7,11),(49496,7,12),(24570,8,8),(48959,8,9),(48903,8,10),(49098,8,11),(49365,8,12),(24892,9,9),(48989,9,10),(49586,9,11),(49685,9,12),(24343,10,10),(49977,10,11),(49764,10,12),(24193,11,11),(48104,11,12),(0x177345,11,29),(0x44a76a,11,34),(0x13e53c,11,35),(0x175c66,11,44),(0x27a926,11,46),(0xfc798,11,49),(0x254109,11,50),(0x198f19,11,52),(0x7fb8b,11,53),(24265,12,12),(0x2382b,13,25),(0x1dab9,13,44),(0x84585,13,50),(0x52dda,13,53),(26582,22,51),(4660,23,40),(0x276c1,24,25),(0x2f71e,24,29),(0x2e49b5,24,35),(9697,24,40),(0x2f1f0,24,46),(0x944be,24,47),(0x71465,24,50),(0x23866d,24,51),(0x5df96,25,29),(32567,25,40),(0x48438,25,44),(0x91a72,25,49),(0x90842,25,51),(0x4ff29,25,52),(0x7badb,25,54),(0x3933b,26,51),(1134,26,52),(68952,28,34),(0x78b88,28,35),(16202,28,40),(0x1c471,29,29),(0x163123,29,35),(14128,29,40),(6241,29,41),(16678,29,44),(0x87350,29,46),(0x47603,29,47),(0x4eb2e,29,50),(0x16afb9,29,51),(0x1e1c1,29,55),(10588,32,34),(4612,32,40),(0x6ac95,32,51),(9865,34,38),(82216,34,40),(0x13eec5,34,44),(0x1ccfbd,34,45),(0x487547,34,47),(0x12866a,34,49),(0x22e599,34,54),(0x1190a0,35,35),(0xf071b,35,44),(0x65c80,35,49),(0x19948,40,52),(2544,40,54),(0x18c3f9,44,46),(0x775a7,44,47),(1764,44,52),(0x2d918d,45,47),(0x193e0b,45,52),(0x71dc3,46,50),(0x124778,46,54),(0x13e4ce,47,47),(0x32770,47,51),(0x108444,47,54),(0x1802ab,49,51),(0xe485f,50,50),(0x14bc99,51,52),(0x25d02c,51,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(487,![13,13,9,-12,-6,-6,-8,-24,-6,-14,-29,40,37]),(1552,![30,-7,12,-13,34,2,2,17,2,-40,-7,-6,-12]),(552,![39,-11,-17,-11,-40,32,-1,14,-12,3,9,18,-14])]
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
theorem conclusion : AffineWireTree.Solves t15103 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15103

namespace W113Vega13.C00.N15105
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15105
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15105.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 7 → CachedRows.Data := ![⟨2,0x2331324961e046118c,0x1010010001211,[.raw 2 0x1df7f75 8 0x13402012c020904]⟩,⟨2,0x10ac9cc70ce2a1cb82,0x110101000120,[.raw 2 0x35ddfdf 10 0x1350201360203020006]⟩,⟨2,0x9c45d2520fbfe6fde,0x110101000210,[.raw 2 0x35ddff7 10 0x1350201370203020006]⟩,⟨2,0xa5292fa7f4ef7006e,0x1001010111201,[.raw 2 0x1f7757d 10 0x1370203020006013502]⟩,⟨2,0x1325265c5f1710cd0a,0x1001010111200,[.raw 2 0x1f7757f 10 0x1370203040135020004]⟩,⟨2,0x18e179b0dd89609100,0x2001010100110,[.raw 2 0x3f777d7 8 0x13202012e020004]⟩,⟨2,0xdcb33513212748be,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13102012c020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15105.length) := [(0x764d4fc83cba19a8c,0,40),(0x26cf93d93055510ca32,0,52),(0xc0267ab6a054e508,3,32),(0xc1fe6e6052d80f0fe,3,38),(0x4f925cb96e1ccebc6,3,40),(0x19fca6f856e75e10dfe,3,46),(0xf35041decb3809bf74,3,54),(0x10551439fc64af3216d,3,55),(0xe25b4ef16c3265aa0,11,13),(0xe214c09da73121b14,11,26),(0x54fe0ea59a3b53a84,13,29),(0x179ef2cb7fafcacfd0,13,35),(0x6eb7f53b8e4651654,14,18),(0x193105591d37c324c,14,34),(0x28fae5f867175d5130,14,36),(0x559f22d977a87c022,14,51),(0x418a51b3d8d9f76916,14,54),(0x685250ae368277859,16,55),(0x1f8acbd68e59d9b758,17,51),(0x17963b568dac868f48,18,18),(0x9406c4e43a06500a8,18,19),(0x1d06116bd20e06fc7c,18,25),(0x331d59d5c3f6d7f2,18,42),(0x1d9f2c75d0004d9228,18,46),(0x15c7eaf0794eb24258,18,50),(0x2fd696c72a6fcaef38,18,51),(0x5218a31c0b404ce7d8,18,52),(0x2de5683289aed835b6,18,55),(0x1064a061f0ac1bd28a,19,47),(0x14088be0176c6c35f2,21,51),(0x9b60377eb5b4eccc,23,40),(0x14088be0176c6c35f2,23,43),(0x163d0b704cf8342d76,23,50),(0x35206b42eb21c29164,23,53),(0xa472d929ba7c07c0,24,24),(0x8280312cb9fd3fb84,24,32),(0x27c316efa7dca44848,24,34),(0xdb4d78d2cd602912,24,40),(0x1c576c85a76c90ca3a,24,46),(0xd5d55382f43f31866,25,47),(0x207e13cd5e4a390b52,25,52),(0xa81a8d46995730a0c,26,35),(0x1c6ec0c01f88b502da,26,46),(0x619933a2214d081da,26,52),(0x3ca434bb45cc931c95,26,55),(0x3c5d6a83288b65bf6,27,40),(0xb509ecdfe6f986a30,27,50),(0x27fdfbed2fa992878,28,28),(0x824a17c233085c29c,28,32),(0x484fd4fd0b033f6d80,28,35),(0x3675e7d551468c720,28,40),(0x5fc18e3d001d11d14,28,46),(0x356babd096f55ec550,28,54),(0x1aa3ab6ba0e3f893bf,28,55),(0x9a5b41e7e57209ad4,29,29),(0x23ffca1adef6608,29,46),(0x3832eb908395102f2,29,47),(0x185f98c8d99c8fe522,29,52),(0x269b84d17805af0cd6,29,54),(0x50703050e4ade4fb64,31,34),(0x745bea0a3d275b2a,31,40),(0xff1cc9231cada00e6,31,46),(0xceaa23fe604931476,31,50),(0x256549dfd4485bb32,32,47),(0x39f30e43e13b1b1f0c,33,35),(0xc3f64c46b06dd17a7f,34,55),(0xde5d430abfcfc350,36,42),(0xf837ba80cfbd26c2,39,44),(0x70478b6baa9b2e816,39,47),(0x58d447d79162a59c,39,53),(0x136ca112c0518fa1c,40,44),(0x1e4dab08d3f010d86,40,48),(0x39550f6c7fe2d6846,40,50),(0x200dab9ded668d69c,42,44),(0x567acbb1e20ae601,42,50),(0xed8900c67e22b6e2,42,51),(0x6e732fc9f268ecfac8,44,46),(0x37471b8058d3fb41c7,44,51),(0x621e3b8863826ee4e1,44,53),(0x97ffec9b3444bbd20b,45,52),(0x56b20404a829d862f0,48,51),(0x4854a528c5f46b3828,49,51),(0x513b31816bb98e9c4d,51,52),(0x18618c4d560cc7eec0,53,53),(0xf5019085af626229e6,54,55)]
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
theorem conclusion : AffineWireTree.Solves t15105 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15105

namespace W113Vega13.C00.N15106
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15106
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15106.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 6 → CachedRows.Data := ![⟨2,0x37f32,0x1001010100120,[.raw 2 0x1f777df 8 0x132020137020404]⟩,⟨2,0x6a569,0x110101000120,[.raw 2 0x35ddfdf 10 0x1350201360203020006]⟩,⟨2,17228,0x1001210110100,[.raw 2 0x1f775df 26 0x323601963101962c012a0229022832240a1d6418029313013702]⟩,⟨2,59903,0x1010010001211,[.raw 2 0x1df7f75 8 0x13402012c020904]⟩,⟨2,0x1beef,0x1010010001121,[.raw 2 0x1df7f5d 25 0x134020a370a360a32052f0a2c041d021c021802120a030f15]⟩,⟨2,0x2316b,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13102012c020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15106.length) := [(23308,0,0),(45469,0,1),(44479,0,2),(44623,0,3),(44723,0,4),(44960,0,5),(45802,0,6),(44214,0,7),(44980,0,8),(44810,0,9),(45080,0,10),(46184,0,11),(45252,0,12),(0x3c4a92,0,35),(0x1c13de,0,46),(0x479e23,0,49),(0x3ade9,0,50),(22688,1,1),(45032,1,2),(45396,1,3),(44824,1,4),(44813,1,5),(45285,1,6),(44809,1,7),(45427,1,8),(44729,1,9),(45027,1,10),(45225,1,11),(45159,1,12),(22948,2,2),(45472,2,3),(44884,2,4),(45090,2,5),(44658,2,6),(45877,2,7),(45265,2,8),(45207,2,9),(44375,2,10),(44918,2,11),(45745,2,12),(23167,3,3),(45058,3,4),(44480,3,5),(44864,3,6),(44873,3,7),(45821,3,8),(44163,3,9),(45007,3,10),(44742,3,11),(45113,3,12),(0x26b60,3,40),(0x18b6a3,3,46),(0x7ccd5,3,47),(22021,4,4),(45773,4,5),(45194,4,6),(45003,4,7),(45810,4,8),(45037,4,9),(45747,4,10),(44266,4,11),(44563,4,12),(22826,5,5),(44889,5,6),(45522,5,7),(44376,5,8),(45830,5,9),(45389,5,10),(44960,5,11),(44846,5,12),(22754,6,6),(44639,6,7),(44975,6,8),(45037,6,9),(45180,6,10),(45674,6,11),(45109,6,12),(23021,7,7),(44849,7,8),(45740,7,9),(44518,7,10),(44877,7,11),(45600,7,12),(22574,8,8),(44573,8,9),(45063,8,10),(45186,8,11),(45071,8,12),(23049,9,9),(45060,9,10),(45041,9,11),(45198,9,12),(56100,9,40),(0x2c4729,9,51),(0x188c10,9,54),(23290,10,10),(44232,10,11),(43688,10,12),(23214,11,11),(46159,11,12),(0x12d5a8,11,18),(0x974cb,11,24),(0x97023,11,43),(0x3fc75,11,50),(0x453a0f,11,52),(0xebec8,11,53),(0x12fb75,11,55),(23293,12,12),(34568,13,25),(978,13,29),(0xf533a,13,35),(53994,14,18),(0x4e2de,14,51),(0xbc9d6,14,54),(39257,15,47),(0x2595e,16,47),(22959,18,18),(0x725a2,18,44),(0x3dec1,18,49),(0x511e3,18,50),(0x3693f,18,54),(14998,23,40),(0x4db8f,23,44),(0x2284d,23,46),(0x28558,23,47),(0x34c4e,23,49),(0xce33f,24,34),(0x1dcaa1,24,35),(0x1f60e,24,44),(0x66fff,24,46),(0x3b347,24,49),(0x5d4e4,24,50),(0x3230d,24,51),(0xb0e55,24,52),(84709,24,54),(20143,25,35),(310,25,40),(0x21d71,25,49),(0x3db71,26,47),(19609,27,40),(20915,27,49),(91272,28,50),(0x3fdd6,28,51),(8471,29,40),(0x1fdbf,29,46),(43895,29,49),(0x569d5,31,46),(0x3c6e3,31,47),(0x3787b,31,49),(0x78cb0,32,51),(0xf212f,34,45),(0x144d57,34,47),(0x5b2891,35,35),(0xd807c,36,44),(341,39,44),(67587,40,44),(9375,40,45),(23851,40,55),(0xebfbe,44,46),(0xc1563,44,50),(0x31330e,44,51),(0x125f8f,44,53),(0x50c65,44,54),(0x3a4be,44,55),(7427,45,52),(0x2deb5,45,54),(0xa2e01,47,52),(0x106fba,47,54),(0x198b67,47,55),(0x241ea7,49,51),(0x1bfc06,49,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(2469,![2,6,3,3,40,-15,-6,1,-21,3,-3,10,0]),(174,![15,5,12,-2,-17,-10,5,7,-1,-1,-39,35,40]),(566,![38,18,40,-2,-7,40,-38,-10,-28,-32,-3,-10,-11]),(665,![12,-12,-12,-40,0,25,7,10,-22,32,5,9,-1]),(425,![40,10,-29,-3,-2,-11,21,-33,4,-16,15,19,-10])]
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
theorem conclusion : AffineWireTree.Solves t15106 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15106

namespace W113Vega13.C00.N15107
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15107
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15107.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x556776536b55df12,0x1010010001211,[.raw 2 0x1df7f75 8 0x13402012c020904]⟩,⟨2,0x2c56feca79858a42,0x1001010200110,[.raw 2 0x1f77fd7 19 0x132020535052e052d1e2414230221081c190f]⟩,⟨2,0x5877cebd951f19e6,0x1001010121001,[.raw 2 0x1f7777d 27 0x135020a3405330f32052f0a2e0a2c04210420081d021902181917]⟩,⟨2,0x162fb9e9ca8650de,0x1001020111001,[.raw 2 0x1f7f57d 28 0x1350208812f0b2a03290b2707b6241e216e1f01be1d01dc180a9413]⟩,⟨2,0x35af3e268fbb7484,0x110121000110,[.raw 2 0x35ddfd7 28 0x8812f0b2a03290b2707b6241e216e1f01be1d01dc180a9413013502]⟩,⟨2,0x1300f16989e0ffd6,0x110101020110,[.raw 2 0x35ddfd7 27 0xa3405330f32052f0a2e0a2c04210420081d021902181917013502]⟩,⟨2,0x2aef211e0484048,0x110120001110,[.raw 2 0x35dff57 12 0x1330203040135012c012b06]⟩,⟨2,0x596031a42491326e,0x2001010100110,[.raw 2 0x3f777d7 8 0x13202012e020004]⟩,⟨2,0x2a502849ec8b5dc2,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13102012c020304]⟩,⟨2,0xd9fe3c6579e91f4,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15107.length) := [(0x3c3147c597af0b4c,3,24),(0x5e92551b660c6a260,3,46),(0x173712a616dbd1d5a,3,50),(0x68d6c968853fd684,9,25),(0x311f46619618f4a,13,47),(0xf9ea34b875da7e46,13,50),(0x5c3d0b5828e23e46,13,53),(0x66391b219826280c,14,18),(0x74d5d366fe97188,14,19),(0x3abc7bc35a746368,14,25),(0x2c0cc00691adb9a4,14,29),(0x772e9022969eed5c,14,34),(0x14926a2898f1170d4,14,36),(0x146dc000bee753c4e,14,51),(0x4e94f6eefc31d13c,14,52),(0x3aca906e629f88da,16,44),(0x2413b63cac8fe918,17,25),(0x15d051b710789660,17,29),(0x46c802d2d8f2d69c,17,35),(0x7c306f03838927ac,17,36),(0x9c6b7e4517d23cf4,17,46),(0x17fdebc12e6e5f8c,17,47),(0x1124813e613acad6a,17,50),(0x3d935217b30e90dc,18,44),(0x8f8efb0a2ff4ec98,18,46),(0x5454b3c981f89402,18,50),(0x5a314797af67c6bc,18,51),(0x2371e6e4f4afc29c,18,52),(0x122901ddb98c0830,19,29),(0x19f9c69d4dd3c6f0,19,44),(0x645bcfb2104e100e,19,49),(0x3c0f6ff98b638130,22,51),(0x6a532415b5032e0,23,40),(0xd6aba5961694168,23,43),(0x1fa0d9a1c7215f7c0,24,34),(0xed809a7dc38475e8,24,36),(0x55f401c1f4a740c,24,39),(0x13e006a3d66b11c8,25,49),(0x916cae36acfa0fd4,26,46),(0x88e6dbc9c6e5dd2e,26,47),(0x21d426ac5c8d67ea,26,53),(0xdefb0cba6508175c,27,36),(0x9f59dbc5b6010a4,28,40),(0x58aecbefd7823364,28,43),(0xccdf83112d06d7f4,28,47),(0xa49f6cba12ef6488,28,51),(0x2dda205af55ec04,29,29),(0x4d0c5cba9daa8ff8,29,33),(0xfdab883f9b89b2e8,29,35),(0x826e236411cfab3c,29,46),(0x10929e37898315330,29,49),(0x63f0a3941a83cce,31,40),(0xc3b3aac6b5838c24,31,46),(0x88663faff5145c34,31,49),(0xd9bcac7a5a0a3d50,31,50),(0x2f414d1c0ce1a7a4,32,32),(0xb4628f2f5ecf8d78,32,34),(0x27234dc7f37bb120,32,35),(0x2dbe35de85477d38,32,47),(0xb3b5358acb604826,33,44),(0x501d4dcf29132a8c,33,46),(0x4426ea046a6c77d0,33,50),(0x3c0f6ff98b638130,33,51),(0xbf082de48ee47e20,34,44),(0xa675c4f217259ff0,34,49),(0xe334fde3732708e,35,38),(0xa43b560d841bfa7c,35,47),(0x2656f5c33539f,39,39),(0x1c80267aa277ab2a,39,47),(0x33923cdaa7402a7,39,50),(0x16620cd7615b6c9c1,44,46),(0x2821d206257ce3edb,44,52),(0x18c4fc08bcee5630,45,45),(0x202d71ed64e4421d5,45,52),(0x9c7eef940224fff8,46,48),(0x4315a3bee70e4708,48,51),(0xafdab757bf1aabd6,49,52),(0x178020a1a88e4f061,49,53),(0x3acd1636ee012eb5,51,52),(0x24ae3f3bfa2f84630,52,52),(0x17991d373ff2355e8,52,53),(0x13b19d9188f7e9beb,53,53)]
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
theorem conclusion : AffineWireTree.Solves t15107 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15107

namespace W113Vega13.C00.N15111
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15111
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15111.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x56513fda15f4dd65592e,0x210010001111,[.raw 2 0x3df7f55 29 0x137020004053605350f3405330a320f2e0a2c0a2b0a22021308122317]⟩,⟨2,0x253acd48241e7599f7a,0x1012010000111,[.raw 2 0x1df7fd5 8 0x131020134020304]⟩,⟨2,0x105619f4dd564d597c66,0x1012010000110,[.raw 2 0x1df7fd7 10 0x1360201340203020006]⟩,⟨2,0xea52b14b073bbcfb55c,0x110020001110,[.raw 2 0x35fff57 26 0x1370219356431642c012a0329012832240a1d0a195a1701fa15]⟩,⟨2,0x4f64603daca91ead3778,0x210010001110,[.raw 2 0x3df7f57 25 0x13702053505330a31142c0f2b0a241422021d1012020d2315]⟩,⟨2,0x4b9ae0d4f085fc98d28a,0x110101011021,[.raw 2 0x35ddd7d 23 0x537052e14240a230221061d02191e030a001413013202]⟩,⟨2,0x77fcf0d09d6fc08668c6,0x1001010100120,[.raw 2 0x1f777df 23 0x132020537052e14240a230221061d02191e030a001413]⟩,⟨2,0x1229cdcc25c24ae92926,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13102012c020304]⟩,⟨2,0x1948fa33db2589da2338,0x2001010100110,[.raw 2 0x3f777d7 8 0x13202012e020004]⟩,⟨2,0x108bd6b4e51e4958bf28,0x100101111200,[.raw 2 0x37dd57f 8 0x12c020304013102]⟩,⟨2,0x25595f20491050ec6b00,0x1001010120100,[.raw 2 0x1f777df 23 0x135020537052e14240a230221061d02191e030a001413]⟩,⟨2,0x452d20c4c32d6ea6f02a,0x1001010110200,[.raw 2 0x1f775ff 6 0x13502013002]⟩,⟨2,0x106dda5514f65c5995e2,0x1010010201110,[.raw 2 0x1df7f57 14 0x136022402230203080134020004]⟩,⟨2,0x23d0cc0b83ff360d8560,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x10155ecae1a4a948e36e,0x1000120111100,[.raw 2 0x1fdf55f 16 0x135022402030601370134012b020008]⟩,⟨2,0xeb5b3109e76f1131526,0x2110101011000,[.raw 2 0x35ddd7f 8 0x12e020132020004]⟩,⟨2,0x629975a8f2d1cdf24f2,0x1201101110000,[.raw 2 0x1f5d5ff 29 0x53605350f3405330a320f2e0a2c0a2b0a220213081223170137020004]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15111.length) := [(0x1181987ad80880e7442c,0,42),(0x944e4402f86f6630abc2,3,40),(0x2d54c10b071216ef2f4a,13,49),(0x17640595a6c1cb1c7380,13,55),(0x1c28bc552e373138238,14,33),(0x842237ed8db46d9ef9a,15,55),(0x5f78e395f5202d3b85d2,16,49),(0x33a83def89b9c460ab92,16,54),(0x8efab9e75771ec91dcc4,17,35),(0xe3e0b4fb0394e694c9ee,17,44),(0x62a691ab0974114c23c,18,18),(0x9f0d02b9cedcfaa9bbf4,18,19),(0x41f7b544213b1b894234,18,29),(0x8aa239d37f63b819a30e,18,46),(0x141be88083e7b5e5efac0,18,54),(0x185bf58f27307ef5c9f8,19,46),(0x7bdfcbe5befd1468af64,19,49),(0x254100468460809bd518,20,24),(0xf051a57944eb6ca69034,21,36),(0x13d6c907fdf633e9e278,21,44),(0x47abc18e37fcb5dd25c,22,32),(0x43ab735889fae88f124,22,40),(0xc8366fca561251c235a6,22,45),(0xd8ad05fc1d372c7fed7a,22,53),(0x13ef20ba5166bffa6fb8,23,32),(0x34c7a21afb8f98dbf560,23,36),(0x14d8aab53f90e908c0,23,40),(0x1727b20dcc0890b74982,23,43),(0x1cffb6418b3d1d3b9d5a,23,52),(0x27d45c0ff57bb222785c,23,54),(0x6e52b5f786cc30b2830,24,32),(0xb84da67d7b259310d73c,24,34),(0xb2b85381c41f9ef2420,24,40),(0x328561547100820982,24,41),(0xc6f0fecf42647a0f044,25,25),(0x87dc416f8e6d6da9848,25,26),(0x3274c013b826bd47cbd0,25,29),(0x31d92f7f984fc12dc7c0,25,33),(0x1f969e18c06d72c13f88,25,36),(0x3577826783168c0c82be,25,44),(0xb0f1baf7c24ac847411a,25,49),(0x1368c92d4a445dd837e4c,25,53),(0x564b8351bd420c9e89f0,26,36),(0x44f53eb69db1754d885e,26,46),(0x1fd5d4c082ec9694ea40,26,53),(0xb27f7caf0136cddc74a0,26,55),(0x15d9ed8c1eb860bd45c,27,35),(0x20cd389e986cd768084bc,27,36),(0x12e5b2be4e49e1f167b40,27,43),(0x11098fe3b48c18fe1ea74,27,55),(0x4169eb2e5aa9dba2ec8,28,40),(0x79671917edff81151668,28,52),(0x386777f1eef6174477fc,29,29),(0x16ac2bda060f095e4c,31,34),(0x1f8d352c9150a55ded24,31,35),(0x1897f3c364938d68370,31,40),(0x4f00da2a5f7627fbbac,32,32),(0x30933552206a7cc58c934,33,36),(0x167daf41ee810437e0774,33,46),(0x19451173916a3c8d59e4,33,50),(0x50dd387bbc6fa6b47404,33,51),(0xeb8cfb61ddbc34a976d6,33,53),(0x928198dee5f6ca550964,33,55),(0x64794ebd852649b34302,35,42),(0x2184585688706440b0d0,36,38),(0x876de456a0935b81654,36,39),(0x62bfd41e7a4c9a24a6,36,41),(0x2cd803aa80f01499f77c,36,42),(0xe85494e36cca40242ac,38,55),(0x8b3fec5f3771e5ae43e,39,44),(0x24918dec72809a1983aa,39,54),(0xb0ce48f091fcefbb46d,40,43),(0xa66aaa2c454df9e2c42,40,55),(0xe60ea04e559fd895cb6,41,54),(0x1ad1e11a0b7dd10b6e8f,55,55)]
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
theorem conclusion : AffineWireTree.Solves t15111 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15111

namespace W113Vega13.C00.N15113
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15113
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15113.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x1c700b74,0x110101000210,[.raw 2 0x35ddff7 10 0x1380201350203020006]⟩,⟨2,0x3f6c65d,0x1001010111200,[.raw 2 0x1f7757f 10 0x1350203040138020004]⟩,⟨2,0x1f51b88,0x110012000110,[.raw 2 0x35f7fd7 8 0x12f020137020304]⟩,⟨2,0x4ed8441,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x43d3a6,0x110210001110,[.raw 2 0x35f7f57 8 0x133020304013702]⟩,⟨2,0x207181,0x1010210001111,[.raw 2 0x1df7f55 10 0x1310224020306013402]⟩,⟨2,0x438695b,0x1010010201110,[.raw 2 0x1df7f57 14 0x136022402230203080134020004]⟩,⟨2,0x374ec07,0x100101111200,[.raw 2 0x37dd57f 8 0x12c020304013102]⟩,⟨2,0x8db88f9,0x1012010000111,[.raw 2 0x1df7fd5 8 0x131020134020304]⟩,⟨2,0x11db0ff,0x1010210001110,[.raw 2 0x1df7f57 12 0x13602240203060134020004]⟩,⟨2,0x24683e6,0x1001102111001,[.raw 2 0x1f5f57d 8 0x137020304012f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15113.length) := [(0x16b13b,0,0),(0x2d6c66,0,1),(0x2d68dc,0,2),(0x851ea85f,0,3),(0x2d694e,0,4),(0x2d6eb1,0,5),(0x2d6eae,0,6),(0x2d6c95,0,7),(0x2d6a0c,0,8),(0x2d6cd7,0,9),(0x2d6af4,0,10),(0x2d6c09,0,11),(0x2d6675,0,12),(0x21b808b52,0,34),(0x117ffdc8,0,49),(0xe5f7e221,0,51),(0x5ecdfa3d,0,54),(0x16b51a,1,1),(0x2d6bee,1,2),(0x2d6881,1,3),(0x2d6b5c,1,4),(0x2d6b97,1,5),(0x2d6b10,1,6),(0x2d6c15,1,7),(0x2d6cf5,1,8),(0x2d6b84,1,9),(0x2d6848,1,10),(0x2d6ec7,1,11),(0x2d6d27,1,12),(0x2ae12358,1,35),(0x45a04d77,1,47),(0x16b2b8,2,2),(0x2d6aa4,2,3),(0x2d6bf0,2,4),(0x2d6a29,2,5),(0x2d6c88,2,6),(0x2d6ee9,2,7),(0x2d6bd5,2,8),(0x2d7030,2,9),(0x2d6d62,2,10),(0x2d692c,2,11),(0x2d6849,2,12),(0x60e1f025,3,3),(0x2d6ab4,3,4),(0x2d6ba8,3,5),(0x2d6b52,3,6),(0x2d6b2b,3,7),(0x2d6f91,3,8),(0x2d6c44,3,9),(0x2d6afc,3,10),(0x7438b82c,3,11),(0x2d6c95,3,12),(0x9ab369f,3,32),(0x7291eb5,3,33),(0x5ed67ca70,3,34),(0x140b569bb,3,45),(0x3b380a65,3,46),(0x48d0dc7c,3,49),(0x5503cd8e,3,51),(0xaf9a1a74,3,53),(0x16b550,4,4),(0x2d6e8b,4,5),(0x2d6b74,4,6),(0x2d6a3b,4,7),(0x2d6df5,4,8),(0x2d694c,4,9),(0x2d672c,4,10),(0x2d6f67,4,11),(0x2d6a55,4,12),(0x16f5d391,4,54),(0x16b365,5,5),(0x2d6b50,5,6),(0x2d6d51,5,7),(0x2d68b2,5,8),(0x2d6f7e,5,9),(0x2d6e33,5,10),(0x2d6942,5,11),(0x2d6dc3,5,12),(0x16b4af,6,6),(0x2d6a33,6,7),(0x2d6cbb,6,8),(0x2d6933,6,9),(0x2d6ee8,6,10),(0x2d688b,6,11),(0x2d6ca7,6,12),(0x16b3e4,7,7),(0x2d6cfb,7,8),(0x2d67cb,7,9),(0x2d6b59,7,10),(0x2d6abc,7,11),(0x2d6c2a,7,12),(0x16b293,8,8),(0x2d6deb,8,9),(0x2d6e1c,8,10),(0x2d69c9,8,11),(0x2d6bab,8,12),(0x16b21d,9,9),(0x2d6b7d,9,10),(0x2d6baf,9,11),(0x2d6bdb,9,12),(0x79a0ae8,9,46),(0x16b33f,10,10),(0x2d6fa8,10,11),(0x2d6bbb,10,12),(0x16b3d1,11,11),(0x2d6b0a,11,12),(0xa6a1f53,11,25),(0x7ebe0a85,11,36),(0x16b397,12,12),(0x2645f69,13,46),(0x1ba783,13,54),(0x22ef9a7,14,36),(0x6a646b3,17,46),(0xde2e999,23,46),(0x4e9d969,24,46),(0x1c3563fb,25,35),(0x549806f,25,46),(0x11766005,26,35),(0x10027ef9,26,46),(0xeff000f,26,54),(0x1204f0c7,28,36),(0x4f0c0a1d,29,35),(0xcedbaa,29,40),(0x425dbb0,29,45),(0x20804af,29,47),(0x258fbc3,29,53),(0x122bb366,30,46),(0x107e93b9,31,46),(0x2ad09419,32,51),(0x124864bc,33,35),(0xbd43ecd,33,46),(0x4e599824,34,35),(0xbf8f1cce,34,45),(0x1bc22684e,34,53),(0xe5768e07,35,36),(0x70f79506,35,54),(0x13f1180,36,45),(0x24570a61,36,47),(0x259b6e91,36,49),(0xa188b5d,36,56),(0x38392b,39,46),(0x21d9a1,40,43),(0x865b14,40,54),(0xa8687a,40,55),(0x1483691,40,56),(0x3a3ccafa,43,47),(0x1d7fd04a,43,51),(0x368a2bc,45,54),(0xc0c01ad,46,54),(0x27f0fec8,47,50),(0x6525d1f8,47,56),(0x29776c3a,49,49),(0x5a96fa9a,49,51),(0x6b8da466,51,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x9f76c3,![0,2,1,0,4,-2,-1,0,-2,1,-3,3,1]),(7487,![3,18,6,0,40,-22,-12,3,-23,8,-33,31,12]),(0x8a739,![26,-5,40,0,1,4,-19,-19,1,-36,7,-3,21]),(0xa2df9,![16,24,-15,40,23,-22,-17,23,-24,-2,29,-20,-7]),(0x577c5,![4,20,-22,0,10,-13,4,11,-13,21,-32,40,15]),(0x4110ae6,![1,-3,0,2,-1,-1,0,4,4,0,-1,1,-3]),(0xacde9,![40,-2,-5,-15,6,-13,-11,-10,21,3,1,-8,17]),(10468,![30,-1,-6,23,9,40,6,-18,-10,-27,-14,12,-9]),(0x19b89b,![17,19,-4,-27,-13,-20,40,6,-7,-24,17,12,-29]),(0x5d19e,![3,-9,11,2,-15,13,9,3,14,-8,-40,38,4]),(0xe79ba,![18,4,5,2,33,-40,5,16,-39,34,-18,22,29]),(0x25870ae,![2,-3,-2,-4,0,-1,-1,2,3,1,1,0,1]),(0x4e0ed,![18,-29,-22,-40,0,-6,-6,24,27,12,8,3,5]),(0x2a36fe8,![2,-2,-2,1,2,4,-1,-2,-1,1,-1,-1,2])]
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
theorem conclusion : AffineWireTree.Solves t15113 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15113

namespace W113Vega13.C00.N15114
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15114
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15114.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x497dd21be569276,0x1001020111001,[.raw 2 0x1f7f57d 28 0x1380208812f0b2a03290b2707b6241e216e1f01be1d01dc180a9413]⟩,⟨2,0xa65c1790ae31fe,0x1001010121001,[.raw 2 0x1f7777d 23 0x13802053605330532052e052c04210220021d02190f13]⟩,⟨2,0x177b08c90b81942,0x1001010200110,[.raw 2 0x1f77fd7 19 0x132020538052e052d1e2414230221081c190f]⟩,⟨2,0x3b54135042f8cc2,0x1012010000111,[.raw 2 0x1df7fd5 8 0x131020134020304]⟩,⟨2,0xe548db01bc32e8,0x1012010001111,[.raw 2 0x1df7f55 10 0x1380136013006013402]⟩,⟨2,0x1dfb21400ab3b44,0x110121000110,[.raw 2 0x35ddfd7 28 0x8812f0b2a03290b2707b6241e216e1f01be1d01dc180a9413013802]⟩,⟨2,0x3751498feebcae,0x110210001110,[.raw 2 0x35f7f57 8 0x133020304013702]⟩,⟨2,0x243e66ac3cc31da,0x1001120111000,[.raw 2 0x1f5f57f 14 0x13801360134022402030a012d02]⟩,⟨2,0x22a346c2e65b984,0x110101020110,[.raw 2 0x35ddfd7 23 0x53605330532052e052c04210220021d02190f13013802]⟩,⟨2,0x23202820ca6a81e,0x1010010201110,[.raw 2 0x1df7f57 14 0x136022402230203080134020004]⟩,⟨2,0x4d0ebc101f4782,0x1010010201111,[.raw 2 0x1df7f55 14 0x13801360130022402230a013402]⟩,⟨2,0x348f90393e229e,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x4f6e9d72a9aa6c,0x110120001110,[.raw 2 0x35dff57 12 0x13302030401380137012f06]⟩,⟨2,0x4a0b3fdf748130,0x1001102110001,[.raw 2 0x1f5f5fd 8 0x13702012f020304]⟩,⟨2,0x3e957a105eb8866,0x2001010100110,[.raw 2 0x3f777d7 8 0x13202012e020004]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15114.length) := [(0x2cdca2a6c9b43f4,3,30),(0xa1de2b89d4a9394,3,32),(0xb7181e6a525398,3,40),(0x362aca70a78a6f4,11,19),(0x48e20cf0275c554,11,26),(0x58c6aae87790f0e,11,44),(0x2dd3a278febe0d0,13,50),(0x6c78ad3ee4e858,14,19),(0x5e94e788bdd2746,14,50),(0xcbc741521695aa,14,51),(0x5a468475ac4d232,16,47),(0x6bbab66539f3dba,16,54),(0xfa014ddf5762fb8,17,36),(0x5c3725a4a11e380,17,46),(0x39cd08d940aa810,18,18),(0x1799533f5fd085c,18,19),(0xe791af830b8194,18,25),(0x38dbe7d6e2cebc,18,44),(0x980b6641148f502,18,47),(0x9e2e28503156ace,18,50),(0x635fe2a9d2542aa,18,51),(0x10b29665d4a5602,19,47),(0x1e157751f0568be,19,50),(0x2d5ff9d23cfeda4,20,54),(0xb7f6e7a4b2a140,22,32),(0x68c5ca5a701d858,22,35),(0xb063daec3bfdd4c,22,36),(0x700e555260eb574,22,47),(0x5a00ab633db643a,22,54),(0x18d29133d50541c,23,43),(0x10226f638e911f70,24,34),(0x237e8ddc07a4e58,24,35),(0x162ff29e0e828a04,24,36),(0x13df15dd1cd3c0,24,43),(0x957a17441ef6ed0,25,54),(0x3244835801e4b1c,26,26),(0x16f8b3551e059534,26,46),(0x63378f63a19aca2,26,50),(0x426d42aeeee830c,26,56),(0x802b1909e6bd9c0,28,36),(0x10e17a2e662634,28,40),(0xf0cbde34c84018,29,29),(0x12f5b69bf3fda4,29,44),(0x1900ddb9dfbac76,29,49),(0x7ceb89052d1b7a,29,54),(0x2b44845273b08f6,30,54),(0xfe8714cc529da80,31,35),(0xbe539e5ec98dc88,31,36),(0x8a3f4f967534f6,31,46),(0xc1ec306b8706b04,32,34),(0x852d0f775335fac,32,35),(0x81e0a53276e3fac,32,36),(0x12c5b0decad21c2,32,43),(0xb78c9b5914b6c36,32,54),(0x19f4180a62a5b56c,33,35),(0x7ea9c947e984e4,33,45),(0xa371a2e69c92f1e,33,46),(0x22e36984e427bd6,33,47),(0x1255a8671fb2f4d0,33,49),(0x19b564f0bc92d426,34,49),(0x1f7933a740f9bb28,34,53),(0xd09a6bd70a844a,36,38),(0x4212ecc1dab750c4,36,48),(0x1732ae2126d7abb,39,47),(0xd07caf614b5ca,40,40),(0x331f0438dfc14d,40,43),(0x35ab4062dee248e,45,45),(0xfbcc42d9be7fa91,45,49),(0x122f814243d504bf,46,48),(0x6557f6a066e6c43,47,48),(0x1d3010369621b8c9,48,51),(0x281f240bdfa62e7,48,53),(0x181ae8d311a31727,49,49),(0xa8c6eb41c27a5a8,49,51),(0x42263c7fc233f9a,52,52)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 83
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t15114 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15114

namespace W113Vega13.C00.N15116
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15116
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15116.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x22261,0x1001010200110,[.raw 2 0x1f77fd7 8 0x132020136020a04]⟩,⟨2,0x68ca7,0x110101000210,[.raw 2 0x35ddff7 12 0x13702013601350131020308]⟩,⟨2,36304,0x110101000211,[.raw 2 0x35ddff5 12 0x13701360131060135020304]⟩,⟨2,0x20fab,0x1012010000111,[.raw 2 0x1df7fd5 8 0x131020134020304]⟩,⟨2,3808,0x1012010001111,[.raw 2 0x1df7f55 8 0x131020304013402]⟩,⟨2,78625,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,54314,0x100120111100,[.raw 2 0x37df55f 12 0x13601350133020308012b02]⟩,⟨2,37879,0x1010210001111,[.raw 2 0x1df7f55 10 0x1310224020306013402]⟩,⟨2,49535,0x102101110000,[.raw 2 0x37dd5ff 8 0x134020131020304]⟩,⟨2,35357,0x100101111200,[.raw 2 0x37dd57f 8 0x12c020304013102]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15116.length) := [(8208,0,0),(17829,0,1),(18121,0,2),(17881,0,3),(16967,0,4),(17592,0,5),(16678,0,6),(16593,0,7),(16596,0,8),(16555,0,9),(16534,0,10),(17894,0,11),(17378,0,12),(15714,0,40),(0xcb4f5,0,46),(0x1f2187,0,49),(0x3e1233,0,51),(8371,1,1),(16312,1,2),(16670,1,3),(17590,1,4),(16821,1,5),(17323,1,6),(17516,1,7),(17041,1,8),(17414,1,9),(17695,1,10),(16481,1,11),(16803,1,12),(0x1a299,1,47),(8336,2,2),(16115,2,3),(16662,2,4),(16733,2,5),(17971,2,6),(17804,2,7),(18193,2,8),(16948,2,9),(17033,2,10),(16223,2,11),(17671,2,12),(0x5babaf,3,3),(17704,3,4),(16820,3,5),(17295,3,6),(17548,3,7),(16997,3,8),(17491,3,9),(17933,3,10),(0x2ab1c1,3,11),(16655,3,12),(0x62447,3,13),(0xc48d86,3,34),(0xd10d6,3,45),(0x214b07,3,47),(0xb5dea,3,49),(0x3d02e9,3,51),(0x2dedea,3,53),(9179,4,4),(17223,4,5),(16371,4,6),(16820,4,7),(15692,4,8),(17503,4,9),(17983,4,10),(17181,4,11),(16095,4,12),(8560,5,5),(17229,5,6),(17352,5,7),(17134,5,8),(17138,5,9),(17592,5,10),(16490,5,11),(16915,5,12),(8646,6,6),(16886,6,7),(17610,6,8),(16614,6,9),(16228,6,10),(17666,6,11),(17837,6,12),(8427,7,7),(17031,7,8),(16848,7,9),(16587,7,10),(17713,7,11),(17433,7,12),(9249,8,8),(16603,8,9),(15736,8,10),(17750,8,11),(18298,8,12),(8879,9,9),(17387,9,10),(17583,9,11),(16531,9,12),(8951,10,10),(17464,10,11),(16072,10,12),(8187,11,11),(17078,11,12),(20544,11,24),(0x27584,11,25),(9162,12,12),(81517,13,49),(0x30ead,14,36),(0x1a8e8,14,46),(0x1f606,15,46),(0x27e20,17,46),(0x66dc6,18,51),(52642,18,53),(0x61626,18,54),(0x2a098,21,46),(22538,23,46),(0x3e9dd,24,46),(112,24,53),(0x25d24,24,54),(3030,25,35),(0xac056,26,35),(72591,26,46),(0x72070,26,49),(52381,27,46),(0x4bfc2,28,36),(0x3c526,29,35),(21319,29,40),(0x6842e,29,47),(12026,29,50),(0x6557c,31,46),(0x261c2,32,36),(0x99490,32,51),(0x41bf8,32,54),(18071,33,34),(0xba350,33,35),(0x31a48,33,46),(0x103ce5,34,45),(0x332a53,34,49),(0x5ba54e,34,53),(0x1e884f,34,54),(0x179443,35,36),(0x5bc70,35,43),(0x1a549e,36,47),(0xbc99a,36,49),(0x6f77a,36,53),(24286,40,43),(7545,40,53),(28250,40,54),(6438,42,46),(0x14ade1,43,47),(89510,43,51),(0x14d728,45,51),(0xb49b5,46,53),(0x117d67,47,50),(0x10447c,47,55),(0x5332c,49,49),(0x37799,50,53),(0x30405,50,55),(0x2843a0,51,53),(0x2bc06,51,54),(78750,53,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x198f8,![0,3,0,1,3,-3,0,0,-2,1,-4,3,2]),(47,![2,-28,-5,-5,-31,30,-2,4,22,-12,40,-31,-18]),(288,![1,-8,22,-12,-36,-4,21,6,40,-18,-35,5,37]),(538,![15,8,20,11,8,17,0,-5,-24,-40,-2,-12,10]),(5453,![0,2,1,-2,-1,-4,4,-4,1,-3,4,3,-2]),(4240,![1,1,-1,2,4,-2,-2,2,-3,-1,0,1,0]),(343,![14,14,-9,16,40,-15,-16,22,-26,-7,3,5,-4]),(42,![36,-28,-40,-33,6,-18,19,25,18,16,25,-38,-7]),(0x242c6,![1,-2,2,2,0,0,-4,2,4,-1,0,0,0]),(45372,![4,3,2,1,-3,-2,1,-1,0,-4,4,0,-2])]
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
theorem conclusion : AffineWireTree.Solves t15116 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15116

namespace W113Vega13.C00.N15117
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15117
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15117.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x42cdd,0x1001010200110,[.raw 2 0x1f77fd7 8 0x132020136020a04]⟩,⟨2,97861,0x1001010121001,[.raw 2 0x1f7777d 21 0x1370205350a32052f052e0a2404210220041d0f11]⟩,⟨2,85400,0x1001020111001,[.raw 2 0x1f7f57d 28 0x1370208812f0b2a03290b2707b6241e216e1f01be1d01dc180a9413]⟩,⟨2,88310,0x1012010000111,[.raw 2 0x1df7fd5 8 0x131020134020304]⟩,⟨2,70083,0x1012010001111,[.raw 2 0x1df7f55 8 0x131020304013402]⟩,⟨2,38982,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x229c7,0x110121000110,[.raw 2 0x35ddfd7 28 0x8812f0b2a03290b2707b6241e216e1f01be1d01dc180a9413013702]⟩,⟨2,38936,0x110101020110,[.raw 2 0x35ddfd7 21 0x5350a32052f052e0a2404210220041d0f11013702]⟩,⟨2,19360,0x100120111100,[.raw 2 0x37df55f 12 0x13601350133020308012b02]⟩,⟨2,70705,0x102101111000,[.raw 2 0x37dd57f 8 0x134020304013102]⟩,⟨2,39807,0x1010210001111,[.raw 2 0x1df7f55 10 0x1310224020306013402]⟩,⟨2,35160,0x1001120111001,[.raw 2 0x1f5f57d 21 0xa3705330a24021d02180217021602120f11012f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15117.length) := [(42722,0,0),(85964,0,1),(85434,0,2),(86040,0,3),(84976,0,4),(85786,0,5),(86511,0,6),(86727,0,7),(87300,0,8),(86222,0,9),(84837,0,10),(86380,0,11),(86099,0,12),(43161,1,1),(86396,1,2),(86416,1,3),(86914,1,4),(86326,1,5),(85507,1,6),(84495,1,7),(85168,1,8),(85718,1,9),(87647,1,10),(85236,1,11),(85217,1,12),(0x154a06,1,49),(42862,2,2),(86098,2,3),(84908,2,4),(85809,2,5),(86154,2,6),(86589,2,7),(87147,2,8),(86273,2,9),(84997,2,10),(85990,2,11),(86129,2,12),(0x7124c,2,46),(43277,3,3),(86908,3,4),(86194,3,5),(85653,3,6),(85379,3,7),(84589,3,8),(85819,3,9),(87039,3,10),(85256,3,11),(85677,3,12),(0x18f8ad,3,34),(0x2d997e,3,35),(0x23103c,3,46),(0xeccd5,3,50),(0x3ccfd,3,51),(0x1bb545,3,53),(0x11b3eb,3,55),(42690,4,4),(85929,4,5),(86330,4,6),(86563,4,7),(85887,4,8),(86793,4,9),(85651,4,10),(85254,4,11),(85849,4,12),(42935,5,5),(86026,5,6),(86172,5,7),(85874,5,8),(86102,5,9),(85705,5,10),(85954,5,11),(86086,5,12),(42926,6,6),(86235,6,7),(85284,6,8),(85964,6,9),(86234,6,10),(86001,6,11),(86255,6,12),(0xbdd0e,6,46),(42884,7,7),(86314,7,8),(84914,7,9),(85886,7,10),(87107,7,11),(85996,7,12),(42929,8,8),(85843,8,9),(86097,8,10),(86238,8,11),(86766,8,12),(42747,9,9),(86705,9,10),(86258,9,11),(85528,9,12),(0x8b573,9,36),(42719,10,10),(85545,10,11),(85762,10,12),(43033,11,11),(86539,11,12),(42943,12,12),(40570,14,29),(8039,14,50),(0x48dd9,14,51),(0x795e2,17,36),(0x5d4bb,17,46),(39831,18,18),(14686,18,36),(0x4a541,18,43),(26729,18,47),(0x5764d,18,50),(0x6c37f,18,51),(0x31f19,18,52),(0x3b1b2,20,47),(8454,22,51),(0x180efb,24,34),(67752,24,35),(0x32fa1,24,36),(77832,24,55),(0x89a9c,26,46),(99389,26,50),(17621,29,47),(43180,29,49),(0x48380,29,50),(0x53289,31,46),(0x25866,31,51),(0x742e0,32,34),(0x1e831,32,46),(0x65b24,32,51),(0x3566e,33,35),(31565,33,46),(0x958d3,33,49),(0xe28b4,33,50),(0x10780a,34,47),(0x8b45b,34,53),(0x2298ed,35,49),(13266,35,51),(42440,36,38),(13342,36,39),(25397,36,46),(0x1296c8,36,48),(0x4901c5,36,49),(0xc3d8c,36,52),(24919,39,47),(25093,40,43),(67040,43,47),(0x2a5d7,43,51),(0xba0b3,43,53),(0x61d8d,44,46),(0xaa4bb,44,54),(21971,46,47),(0xa76f1,46,48),(0x7523b,46,50),(0xe19f1,47,48),(0x3b438,47,49),(0x11e12b,47,50),(0x82dcf,48,51),(0x59a1b,49,49),(0x2dbbd9,50,50),(0x953f1,51,55),(34169,55,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(54160,![1,4,1,0,3,-2,-1,-1,-2,0,-4,3,2]),(139,![12,38,8,1,29,-23,-6,-13,-17,-4,-40,33,22]),(152,![22,-40,14,-35,-20,-3,4,29,31,-9,-29,29,20]),(19297,![4,-3,3,-2,4,1,-2,-3,-3,-3,4,1,0]),(227,![37,-33,35,-23,39,9,-16,-30,-29,-26,40,7,-3]),(2214,![2,1,32,40,-7,9,-12,18,0,-35,-12,-14,4]),(183,![4,31,34,-20,-25,-8,-30,-31,40,9,10,-13,0]),(2728,![21,11,6,-17,-13,-5,-24,39,-40,30,6,-31,30])]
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
theorem conclusion : AffineWireTree.Solves t15117 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15117

namespace W113Vega13.C00.N15120
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15120
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15120.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x1edd0,0x110101011021,[.raw 2 0x35ddd7d 8 0x135020404013202]⟩,⟨2,0x1afd8,0x11012000011,[.raw 2 0x3d77ff5 10 0x13702012c020c020306]⟩,⟨2,96182,0x110201001011,[.raw 2 0x35fdf75 31 0x135023234193301e131192e01af2c04290128322432221419018c1802f717]⟩,⟨2,83663,0x110101001021,[.raw 2 0x35ddf7d 8 0x135020132020404]⟩,⟨2,0x2a540,0x21011000011,[.raw 2 0x3f75ff5 10 0x13702012e0222020206]⟩,⟨2,77460,0x1010210001111,[.raw 2 0x1df7f55 10 0x1310224020306013402]⟩,⟨2,44511,0x1001010200110,[.raw 2 0x1f77fd7 16 0x132020137012e012c0222020302000c]⟩,⟨2,73777,0x1001010100120,[.raw 2 0x1f777df 8 0x132020135020404]⟩,⟨2,22101,0x1100102111100,[.raw 2 0x17df55f 10 0x12c020c020306013702]⟩,⟨2,0x1a023,0x1120100111100,[.raw 2 0x17df55f 10 0x12e0222020206013702]⟩,⟨2,56686,0x1012010000111,[.raw 2 0x1df7fd5 8 0x131020134020304]⟩,⟨2,28745,0x1012010001111,[.raw 2 0x1df7f55 8 0x131020304013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15120.length) := [(2487,0,0),(4797,0,1),(4881,0,2),(4830,0,3),(5000,0,4),(5083,0,5),(4851,0,6),(4897,0,7),(4972,0,8),(4721,0,9),(4947,0,10),(5054,0,11),(4671,0,12),(0x7e868,0,13),(0x2804a,0,25),(0x1e9fb7,0,26),(0x25c842,0,34),(0x2e0fe4,0,35),(0x4578bb,0,46),(0x8edc6,0,50),(0x182130,0,53),(0x234458,0,55),(2457,1,1),(4538,1,2),(4575,1,3),(5119,1,4),(4777,1,5),(5373,1,6),(4677,1,7),(5170,1,8),(5157,1,9),(4779,1,10),(4638,1,11),(3691,1,12),(2919,2,2),(4887,2,3),(3595,2,4),(5402,2,5),(5598,2,6),(4467,2,7),(4865,2,8),(4718,2,9),(4705,2,10),(4700,2,11),(5903,2,12),(2670,3,3),(4108,3,4),(5296,3,5),(5037,3,6),(5115,3,7),(4150,3,8),(5382,3,9),(4940,3,10),(4653,3,11),(6139,3,12),(0x3c228a,3,34),(0x4de9b3,3,46),(0x63bfe4,3,51),(3003,4,4),(4022,4,5),(3787,4,6),(5845,4,7),(5726,4,8),(5452,4,9),(5460,4,10),(5355,4,11),(2405,4,12),(0xacb86,4,46),(2577,5,5),(3622,5,6),(5410,5,7),(5276,5,8),(4362,5,9),(5560,5,10),(5542,5,11),(6013,5,12),(2100,6,6),(5380,6,7),(5725,6,8),(5199,6,9),(5112,6,10),(5010,6,11),(6324,6,12),(2326,7,7),(4496,7,8),(4709,7,9),(4488,7,10),(4992,7,11),(4557,7,12),(1629,8,8),(5147,8,9),(4666,8,10),(4436,8,11),(5164,8,12),(2406,9,9),(4629,9,10),(4627,9,11),(4512,9,12),(2326,10,10),(5080,10,11),(4918,10,12),(2415,11,11),(3826,11,12),(0x3903b,11,26),(0x20352,11,33),(0xfe372,11,36),(0x3f742,11,46),(0xb4033,11,47),(0x2fc85,11,49),(2201,12,12),(0x38ed94,12,35),(0x281f3,18,33),(0x1efb8,18,44),(98768,18,49),(47611,23,49),(99105,24,34),(0x6859e,24,35),(0x281c2,24,49),(0x218a6,24,53),(17142,25,49),(0x438f6,25,51),(37194,26,34),(0x4354a,26,46),(22191,26,51),(81720,29,36),(0x2089f,29,45),(0x1cd9e,29,47),(78310,29,53),(0x94da1,32,36),(0x4df3a,33,36),(332,33,40),(0x52664,33,47),(23943,33,53),(0x4ff7a0,34,36),(0x2a98a9,34,45),(0x227d0e,35,44),(0x94df9,35,49),(0x13b9b4,35,50),(0x3ea381,36,44),(0x378dac,36,46),(0x64a438,36,49),(0x8a5fd,36,51),(0x9872d,44,46),(0xd45d3,44,47),(0x415e1,44,53),(9667,45,46),(0x1d5c4f,45,49),(0x4876f,45,53),(17444,46,46),(0x3ea75,46,51),(0x17c70d,47,49),(0x1d461,47,51),(0x1e8cb,47,54),(0x91c2f,49,50),(0x306f0,50,50),(1438,51,53),(0x46b9f,51,55),(0x110cfa,53,55),(82221,55,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(14558,![0,3,-3,0,4,-2,-3,3,0,0,-2,3,0]),(38239,![0,4,1,-2,0,0,2,-4,-1,-1,-2,0,4]),(1937,![0,8,20,40,5,10,-23,3,-19,-36,20,-9,23]),(28578,![0,1,0,-1,-1,4,-2,1,-3,3,-2,-4,0]),(200,![0,16,-27,-20,40,-13,-13,0,2,9,4,5,-35]),(154,![0,14,-4,3,-11,-34,-40,28,11,18,16,11,32]),(1180,![0,16,-2,-17,23,-3,14,-14,-33,13,-14,-2,40]),(342,![0,4,5,2,16,-6,-1,-21,40,-20,-24,26,16]),(515,![5,-6,-37,-7,33,-26,-22,40,11,21,0,20,-39]),(210,![5,-17,0,33,-4,40,-39,18,-9,-33,30,9,-7]),(359,![10,-12,14,-35,15,27,15,-23,22,-31,-14,22,-40])]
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
theorem conclusion : AffineWireTree.Solves t15120 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15120

namespace W113Vega13.C00.N15122
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15122
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15122.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0xcfab0e0d10b138,0x1001010100120,[.raw 2 0x1f777df 8 0x132020135020404]⟩,⟨2,0x634aca62f1d18,0x1010010201111,[.raw 2 0x1df7f55 14 0x13801350131022302040a013402]⟩,⟨2,0x5bce0dff02ad08,0x1000210111100,[.raw 2 0x1ff755f 12 0x13802040401350134013106]⟩,⟨2,0x2e245ae88895c4,0x1012010001111,[.raw 2 0x1df7f55 8 0x131020304013402]⟩,⟨2,0x4613bef3bb6c2e,0x2100100111100,[.raw 2 0x37df55f 6 0x13702012b02]⟩,⟨2,0x6b09b7c25b055e,0x110201001011,[.raw 2 0x35fdf75 33 0x1350219381934193301c831192e01af2c0429012832220a1d141901821802de19]⟩,⟨2,0x31122b56338ba,0x110101011021,[.raw 2 0x35ddd7d 8 0x135020404013202]⟩,⟨2,0x1fe5fc25e70534,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x3a40ea52813b8e,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13102012c020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15122.length) := [(0xda3eb8cff21d8,0,42),(0xeba07a844a3f0e,0,53),(0x25ca549a0067852,2,51),(0x97520575a9e750,3,13),(0x5f876d4c5d9e68,3,24),(0xe4cb6455d1c7d8,3,26),(0x2a5df3da3c1d0,3,40),(0x46df8546b329eb4,3,51),(0x184a12d850d4858,11,11),(0x292aca53dc3f2c,11,18),(0x1d7b800270cd6a0,11,26),(0x1893a2f04fabcb4,11,55),(0x4986fb516bfea4,13,18),(0x5898526bc5a174,13,24),(0x67df55933078e0,13,47),(0x330c2e5b5e5ee0,14,25),(0x12bc219d03c086,14,47),(0x4d99ad3d24aaa,14,55),(0x13ec227e6345f0c,14,56),(0xe2897bd701b25a,15,47),(0x5049f48b06b3e0,17,47),(0x6803ccc775a10c,17,51),(0x2ea884dfcf4398,17,56),(0x5fac0523c6dcf0,18,55),(0x27fac15285b99b8,21,35),(0x1fff6f9980cbcc,21,49),(0x5468d356582b4a,21,56),(0x5ecc0631d00ebe,22,49),(0xcd9776e167c628,22,56),(0x7f9e455d5b8158,23,46),(0x299b67ab352ec4,23,47),(0xccd1d7d375bb0,24,25),(0x34e446d1705cb60,24,34),(0x1a38d0aa334e5b0,24,35),(0xdf6eced480ea2,24,40),(0x12d2ddc80db2db6,24,43),(0xbe480b676ddaca,24,46),(0x7b8d592b1fec2a,24,47),(0x6a11dca1f20dec,24,53),(0x232fd0d989db232,24,56),(0x364dba7b1e0504,25,25),(0x9384446afd4c30,25,35),(0x122925ef246b516,25,44),(0x7d203f610ad96,25,47),(0x1b86d09d8b752ce,25,49),(0x38ec256637b30,26,35),(0x11b588aaec8b9d4,26,46),(0x4a331d74bd1d2,26,47),(0xf49e64374c65ba,26,56),(0x7336e9244f0ad0,28,34),(0x33f3155df5412,28,51),(0x1c8fb2ca290694,29,29),(0x3e35f64289f434,32,34),(0x401aca51a42808,32,35),(0x90b4715d951f3c,32,49),(0xfcde2eac83d810,32,56),(0xec6131ea352306,33,46),(0x530cc781a6dd96,33,49),(0x38f4d4e7b47311a,34,45),(0x28d0561e39da60a,34,49),(0xd48bb3e545890,35,40),(0x11c46fb46858b8a,35,44),(0x12928a95537c908,35,45),(0x111e360c121dc62,36,45),(0x771740ab69f88c,36,49),(0x3dc369a485683,38,56),(0x2dee2e159607,40,40),(0x7f37c8c97de495,44,47),(0xd6e35dd67b0ff4,44,53),(0x1aed4ceb1df26db,44,54),(0x4deed0ccfe52296,44,56),(0x17ddcf60c8785fd,45,45),(0x2848067bd145655,45,46),(0x305e17182d3546d,45,49),(0x291fb2f4578fc6d,45,53),(0xeab278e142fb1,45,54),(0xf68e90cdee64a,45,55),(0x100d50eb0c6ea22,46,46),(0x283e68823cb5d82,49,53),(0x1821e7bbae5416f,52,52),(0xddad8742ce2ac,53,55),(0xf2cba2816a7876,55,55),(0x534e64970a65c0,56,56)]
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
theorem conclusion : AffineWireTree.Solves t15122 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15122

namespace W113Vega13.C00.N15125
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15125
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15125.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x1f0e858116679cfcfc0bc,0x2000100111100,[.raw 2 0x3fdf55f 8 0x13a02012b020b04]⟩,⟨2,0x2287b97e6429e9b39850,0x2100100111100,[.raw 2 0x37df55f 6 0x13702012b02]⟩,⟨2,0x7ddd4692296bfb127cd4,0x1000200111100,[.raw 2 0x1fff55f 19 0x13a02013501340133012b020902070200020f]⟩,⟨2,0x91c680a7baa3fbcb0900,0x110012000110,[.raw 2 0x35f7fd7 14 0x12f02013a0134012b020302000a]⟩,⟨2,0x1bccbfa34503621ed1c4,0x110012000111,[.raw 2 0x35f7fd5 12 0x12d02013a0134012b020308]⟩,⟨2,0x76edcc8fadc255bdb9d4,0x110011000210,[.raw 2 0x35f5ff7 10 0x12f02013a0209020006]⟩,⟨2,0x96c6b2c8450f02212e4,0x1000210111100,[.raw 2 0x1ff755f 12 0x13a02070401350134013106]⟩,⟨2,0x1effdecec7ec526c48794,0x1001010100120,[.raw 2 0x1f777df 8 0x132020135020404]⟩,⟨2,0x8f22b3addfd979873f5c,0x1010010201110,[.raw 2 0x1df7f57 16 0x13a01390135022302070a0134020004]⟩,⟨2,0x18459a7c5176f8bcbe68,0x110101001021,[.raw 2 0x35ddf7d 23 0x13502053a053805330a320220021a02190218020d0f13]⟩,⟨2,0xef5044360dcc21f1b2a0,0x110201001011,[.raw 2 0x35fdf75 25 0x13502193a193419330196317d2c042901280a196418029313]⟩,⟨2,0xacdcf63a4eab837910e8,0x110101010021,[.raw 2 0x35dddfd 10 0x1380224040132020304]⟩,⟨2,0xc3ac7bdbd6458d34fb4,0x110101011021,[.raw 2 0x35ddd7d 8 0x135020404013202]⟩,⟨2,0xc94a7d8819731a45cd2c,0x110011000120,[.raw 2 0x35f5fdf 23 0x12f02053a05390a350a22021d021a0219021802120a13]⟩,⟨2,0x387ae55e9fffe523faec,0x101101210000,[.raw 2 0x375ddff 14 0x13402013a01350131022302070a]⟩,⟨2,0x1de1a92b86888ef2dac,0x1012010000111,[.raw 2 0x1df7fd5 8 0x131020134020304]⟩,⟨2,0x97dff9438f2e822764d4,0x111001020011,[.raw 2 0x357dff5 8 0x13802013a020704]⟩,⟨2,0x2bd3293633b0cf9498c0,0x110210001110,[.raw 2 0x35f7f57 14 0x133020304013a0134012b020008]⟩,⟨2,0x20a1eae5db426a322650,0x2110101011001,[.raw 2 0x35ddd7d 8 0x12e020004013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15125.length) := [(0x621c6a0c195ab69c1570,13,13),(0x763dcbe59e181b3cd228,13,26),(0xf4fe69300f03e90ec1b0,13,46),(0x29347aafd75dc1f999e30,13,53),(0x30341d6578d2d92a1c544,13,56),(0x53b1e5a9c0675356ce20,14,14),(0xd090eef46d8fc0ab5d8,14,18),(0x9d4f358ccc3c75f628d10,14,35),(0x252b93a9397159d6dd654,14,53),(0x2289a06c4839d4c5b3798,14,55),(0x10514663af06eeb147f70,15,45),(0x91bbc8507f5225888d0,15,58),(0x8841a479cba62a30f1a4,16,49),(0x11cdeb8df224c2b079cd8,17,35),(0x255eecad9794168742184,17,53),(0x2c83c066005d201b3998,17,58),(0x7da0e87d948e64845510,18,18),(0x29aa2e950486c0dcb724,18,46),(0x1758d480553ed54a8b100,18,58),(0x27b7d93bc1b632c715a98,19,58),(0x535f82e0e4bceb440838,21,47),(0x1437c9584d6f1d4dadcc,21,50),(0x4f306f33e79b1db6f61e8,22,34),(0x15632430ab66c4a0d6c2,22,40),(0x91c62c3e8d52bd0736a8,23,32),(0x1b2227a43c59b20e328c,23,40),(0x13d76e1c5926ccf194440,23,51),(0x40f232f83de4f669a8f8,23,57),(0x1dc5ba939114be9930,24,24),(0x4302ecef5513d4dd77f0,24,25),(0x4759f83136b4122ac78a,24,40),(0x48de89af8ae6a9b982ebc,24,51),(0x377ff4949259523e2aa0,25,25),(0x62c691ddaf9035e06a88,25,29),(0x2353f6631ed6be71dda,25,40),(0x2c563d5fb122a487f284,25,43),(0x46a793215ad63de8b4b0,25,49),(0x1411398bad7cb85228414,25,57),(0x1679864ddf3aa8b98068,26,26),(0x46a209369578306535248,26,35),(0x1739f4baa189b1ae23628,26,46),(0x2ae13d6d32b0d7d97094,26,57),(0xabab6f26dc91807f8a24,27,43),(0x355ac9f21c060823c5550,28,50),(0x2602170e7d819164019a4,28,53),(0x55e15190fdd1725216e,29,40),(0x13c3c2cf48d4a509110f0,29,53),(0x2a7e5d83baddd40b800a0,31,34),(0xf6ce012418b863c07b40,31,49),(0x1b93b001bfd4cc9c3574c,31,57),(0xca475bfab7182ee28860,32,36),(0x31f2eb7b6f94b0e3d76e,32,40),(0x228477da68ee8f1215da0,32,51),(0x1ef7b30bc64666576d2,33,40),(0x2dd0855b2846ec67748,33,47),(0x408e2bc691b23e79d070c,33,51),(0x5288a22df160f02fc4cbc,33,53),(0x8250bd165aa534efbe6c,35,39),(0x7ffbfea729049d2c2954,35,42),(0x52412e1e28d0e320e272,38,53),(0x7e61764c2b33a0311a72,38,58),(0x75d91668029fef0fabe0,39,57),(0x18c75deba247574979f,40,43),(0x6d19c43c83286a99aca3,40,56),(0x22c24ad2f83c9719e01e,41,47),(0x2066eb800769c7a62482,42,44),(0x3656d7f3a1046ef522f8,42,45),(0xa114875bcb92d418580,42,47),(0x20bdb832a038af4421c6,42,58),(0x14b89bfdf242d4f74104c,44,58),(0x1f0a9505e5af51de0413a,46,56),(0x5756ab5d73e32b2683dd8,52,52),(0x2ff92710a049711abb1d6,55,55)]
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
theorem conclusion : AffineWireTree.Solves t15125 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15125

namespace W113Vega13.C00.N15127
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15127
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15127.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x7502d,0x110101000210,[.raw 2 0x35ddff7 6 0x13602013b02]⟩,⟨2,8729,0x211011000011,[.raw 2 0x3d75ff5 6 0x13a02013702]⟩,⟨2,44859,0x1001010101120,[.raw 2 0x1f7775f 10 0x1320203040138022404]⟩,⟨2,10854,0x1001010100120,[.raw 2 0x1f777df 8 0x132020135020404]⟩,⟨2,40495,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013702]⟩,⟨2,23954,0x2100100111100,[.raw 2 0x37df55f 6 0x13702012b02]⟩,⟨2,0x23f31,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13702013a02]⟩,⟨2,3231,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,75293,0x1012010000111,[.raw 2 0x1df7fd5 8 0x131020134020304]⟩,⟨2,89385,0x1012010001111,[.raw 2 0x1df7f55 8 0x131020304013402]⟩,⟨2,76674,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15127.length) := [(27437,0,0),(54757,0,1),(53314,0,2),(53797,0,3),(53531,0,4),(53891,0,5),(54400,0,6),(54672,0,7),(53575,0,8),(55100,0,9),(54253,0,10),(53736,0,11),(54248,0,12),(0x148824,0,26),(32508,0,40),(26412,1,1),(53581,1,2),(54202,1,3),(54858,1,4),(52946,1,5),(53477,1,6),(55661,1,7),(55296,1,8),(54463,1,9),(54748,1,10),(54839,1,11),(54233,1,12),(25858,2,2),(53113,2,3),(53565,2,4),(55307,2,5),(56036,2,6),(54232,2,7),(54216,2,8),(55371,2,9),(53063,2,10),(54418,2,11),(53570,2,12),(0x19ba4,2,46),(26294,3,3),(55286,3,4),(53268,3,5),(55089,3,6),(53913,3,7),(54379,3,8),(54190,3,9),(53882,3,10),(54277,3,11),(54367,3,12),(0x99d6b,3,46),(0x12d420,3,49),(0x2134fe,3,57),(0x72ec0,3,58),(0xd917f,3,59),(27194,4,4),(55109,4,5),(52941,4,6),(54903,4,7),(53528,4,8),(54114,4,9),(53646,4,10),(54641,4,11),(52537,4,12),(392,4,40),(26448,5,5),(54242,5,6),(53762,5,7),(55593,5,8),(53269,5,9),(54444,5,10),(54549,5,11),(54917,5,12),(26725,6,6),(54208,6,7),(54753,6,8),(53813,6,9),(54603,6,10),(54154,6,11),(54330,6,12),(26553,7,7),(52838,7,8),(53722,7,9),(54427,7,10),(53264,7,11),(54886,7,12),(26441,8,8),(53953,8,9),(53535,8,10),(53530,8,11),(53939,8,12),(26885,9,9),(54960,9,10),(53531,9,11),(55248,9,12),(26922,10,10),(53919,10,11),(53807,10,12),(26950,11,11),(54126,11,12),(26745,12,12),(0x21fa9,12,35),(0x48fcc,14,36),(55174,18,44),(51186,18,55),(71790,20,47),(6307,23,40),(0x5d449,24,35),(0x52cb9,25,35),(0x40a29,25,47),(53352,25,56),(67849,25,58),(0x11ac5f,26,35),(0xc1fa4,26,46),(0x3b328,26,58),(0x6432c,26,59),(0x4fb77,29,47),(56572,31,46),(0x111a7d,32,36),(13203,32,40),(0x978c9,32,47),(0x9c1b3,32,53),(0x97ba2,33,35),(10488,33,40),(34052,33,53),(0x110abb,34,45),(0x42c960,34,59),(0x20a50e,35,36),(0x190489,35,46),(0x420e4,35,47),(0x203031,35,50),(0x9ba5c,35,55),(0x164004,35,57),(78507,36,40),(0x1c8709,36,49),(0xb5621,36,53),(0x1d0bc5,36,57),(692,40,40),(11308,40,56),(5465,41,47),(0x73acd,43,47),(76933,43,51),(0x13d1e8,43,53),(0x5b1bb,43,57),(90180,44,46),(0xfad13,44,50),(0xa28ba,44,53),(62060,44,55),(97646,45,46),(0x59520,45,51),(0x64b13,45,57),(0x8bacd,46,50),(9031,46,51),(0x52bab,46,53),(0x495ea,46,55),(0x36eaa,46,59),(0x27517,47,47),(0x21fcfb,47,53),(0x7a19c,47,54),(0x179dd3,47,57),(0x278236,51,59),(0x122c2f,53,59),(0xc3ca5,56,58),(38130,56,59),(0x79b56,57,57),(0x203189,57,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(584,![2,21,-21,9,40,-13,-28,17,-14,-7,3,7,-16]),(1070,![4,-15,-4,-18,7,18,-3,-6,4,-3,40,-28,-29]),(858,![2,26,5,-14,21,-3,17,-40,-24,-17,2,-20,24]),(1688,![6,17,30,40,-21,24,-26,-6,-21,-10,6,-9,-6]),(577,![13,-21,40,3,18,-34,-20,1,25,-22,22,4,22]),(525,![40,14,-10,-4,-21,-22,-1,20,-15,27,19,-18,19])]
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
theorem conclusion : AffineWireTree.Solves t15127 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15127

namespace W113Vega13.C00.N15128
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15128
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15128.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x709c7e2cbc05f10915a,0x110201000010,[.raw 2 0x35fdff7 17 0x13b02012a01280a210a1a181846003c0d]⟩,⟨2,0x290944403742e7cb694,0x110201000011,[.raw 2 0x35fdff5 24 0x13b020004012a01290128012701261421141a461801af11]⟩,⟨2,0x86b58fca66689c6830e,0x110101000020,[.raw 2 0x35ddfff 20 0x13b02012a012901280127012614215a1a01af0f]⟩,⟨2,0x278895e47e70f9c7646,0x211011000011,[.raw 2 0x3d75ff5 6 0x13a02013702]⟩,⟨2,0x1890230bd70a40cddc,0x1012010000110,[.raw 2 0x1df7fd7 10 0x1390201340203020006]⟩,⟨2,0x138bad7e2b09bc99baa,0x1012010000111,[.raw 2 0x1df7fd5 8 0x131020134020304]⟩,⟨2,0x27f2dcc7c30c19e1aa,0x1012010001110,[.raw 2 0x1df7f57 10 0x1390203040134020004]⟩,⟨2,0x4f0e8e52e07379cfd2,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013702]⟩,⟨2,0x79aa664eca79f53d4,0x2100100111100,[.raw 2 0x37df55f 6 0x13702012b02]⟩,⟨2,0x1a1986cc95e9af59d04,0x1001210111100,[.raw 2 0x1f7755f 24 0x12a01290128012701261421141a461801af11013b020004]⟩,⟨2,0x2415b9e8bb2b5982df6,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0xeb6e4371b6db772eec,0x1001010100120,[.raw 2 0x1f777df 8 0x132020135020404]⟩,⟨2,0x21ff23870023bcc44a0,0x1001010101120,[.raw 2 0x1f7775f 10 0x1320203040138022404]⟩,⟨2,0x743679e63c57e80d0c,0x100101111200,[.raw 2 0x37dd57f 8 0x12c020304013102]⟩,⟨2,0x11aa60b0274ec216bae,0x1011010000210,[.raw 2 0x1d77ff7 10 0x13902012c0203020006]⟩,⟨2,0x2c8d8aabdb2aab1a86a,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13102012c020304]⟩,⟨2,0xbc0cd4d5be5e5afe30,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x19ce5209f77b93ea992,0x102101110000,[.raw 2 0x37dd5ff 8 0x134020131020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15128.length) := [(0x2937c4b6ee36690c9a,0,40),(0x679482f521cd3408b0,0,41),(0x171b25ac01f2654f492,0,42),(0x299fca65582586d48f8,13,46),(0x1b819321714f2593a76,13,56),(0xd834f8e3be286c7b6be,13,58),(0x1a0e760b41dad51cbcc,14,25),(0x11bd79952cc7e2dd0a68,14,36),(0x3bd68935f487af765fa,14,55),(0x4c97806db36de095244,15,35),(0x494fa5862c85ba51708,15,45),(0xa5b6afee79183f5c1ea,17,47),(0x529e0c135298c3ef848,18,18),(0x149598e560e1e492e88,18,23),(0x4157b8c80feda42e334,18,24),(0x64c9cbfdc644f916a0,18,25),(0x4bbb22f66204f1659be,18,46),(0x39a1dfaaf7212199b7a,18,47),(0xafff386b1b72332f9b8,18,50),(0x2d1a979df87b856bd0c,19,46),(0xae7b7dae8e3577c4d6,19,47),(0xa4ca0759672a8abd718,20,35),(0x6c0d22bc87a11795d38,20,47),(0x6e5888a7a635ee34370,22,35),(0x16dc043eea7073aef2,22,45),(0x30e6f3137afb1601c34,23,35),(0x9f02f1a77a3bc59d9c,23,40),(0x296c916b5cb5610bfd0,23,49),(0x7c5b47f04baf2693856,23,57),(0x1741bea3d13af658e9a,23,59),(0x18118b07d85eaf7d508,24,24),(0xf3737d548aa5b02bc2,24,40),(0xf38e041d21255ab8b2,24,44),(0x7984798865da72a3fe0,24,57),(0x5dbbf24aca69a33ca4,25,43),(0x178f473dc08534ef268,25,46),(0x51da4e4d18a3ba49a8c,25,56),(0x303bb4214de19710a6a,25,59),(0x3d30cb62b688e5fbc1f4,26,35),(0x1803d7222a52907c012e,26,46),(0x9a5bdb12f40abdd67b8,26,47),(0xc240f708b2df14bf24e,26,58),(0x4e76e419f1c2fa74f0,28,40),(0x2d9a7c4221e6ebb6182,28,47),(0x81c994ed87b186cd590,29,59),(0x5890bc5ebfa3587fc,31,40),(0x138a30d16e2c48aa694,32,32),(0xc936744f73f452b4680,32,35),(0x2e75abf059f152e94584,32,36),(0x7aa8e8ad29ff94860a,32,40),(0x20fb255f5c939b5534e,32,59),(0x109e67d19cf62107e648,33,35),(0xa935d061dfedfcbfd7a,33,45),(0xa7ee28d57e85cd96bd4,33,46),(0x5d5c6e3f46fd264962,35,38),(0xa2f0f3dc9f3e4e7ddee,36,49),(0xafc9e08a55d68b31cc,38,59),(0x15fa6d6ac10bb054e12,39,47),(0x5a07be8c56849196e,40,40),(0x1298c8b342a0f0f4a36,40,45),(0x13eae0f41027a7dcb88,40,49),(0xbfb56e622f01eb6cc7,40,51),(0x803ffe9fa509cd2cc5,40,59),(0x11d66bd6eed858e89c0,41,59),(0x15638782f2eabcb91361,45,49),(0x4b179409729f924ce1,46,46),(0x647bdebfd94f5d51b71,46,47),(0x6fe2865cec3fd894144,46,53),(0x13015788abe58c7bfbd0,46,55),(0x7394e465eb499e37b51,49,49),(0xb6c544ff3940fc24a18,53,53),(0x350ed353e89caa22601,55,55),(0x84558c88ee64c7357b9,56,58),(0x14a74749b2ef2a6b3c08,59,59)]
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
theorem conclusion : AffineWireTree.Solves t15128 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15128

namespace W113Vega13.C00.N15129
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15129
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15129.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x55a01e4,0x110101001021,[.raw 2 0x35ddf7d 8 0x135020132020404]⟩,⟨2,0x7346158,0x110201001011,[.raw 2 0x35fdf75 31 0x135023234193301e131192e01af2c04290128322432221419018c1802f717]⟩,⟨2,0xe3cb1ea,0x2100100111100,[.raw 2 0x37df55f 6 0x13702012b02]⟩,⟨2,0x2ee7a0b,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x6af2163,0x110101011021,[.raw 2 0x35ddd7d 8 0x135020404013202]⟩,⟨2,0x6d9e292,0x1001010200110,[.raw 2 0x1f77fd7 8 0x132020139020a04]⟩,⟨2,0x4d18991,0x1001010100120,[.raw 2 0x1f777df 8 0x132020135020404]⟩,⟨2,0x4d34496,0x1012010000111,[.raw 2 0x1df7fd5 8 0x131020134020304]⟩,⟨2,0x1134f1d,0x1012010001111,[.raw 2 0x1df7f55 8 0x131020304013402]⟩,⟨2,0x11050a5,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x48fc8f1,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15129.length) := [(0x99df1,0,0),(0x134255,0,1),(0x134194,0,2),(0x134048,0,3),(0x134234,0,4),(0x13421d,0,5),(0x133f8e,0,6),(0x133fa8,0,7),(0x134145,0,8),(0x1340c7,0,9),(0x133f37,0,10),(0x133f86,0,11),(0x133ff8,0,12),(0x1db642c,0,40),(0x1a06d175,0,46),(0x99fd4,1,1),(0x13429d,1,2),(0x1342c1,1,3),(0x133fb3,1,4),(0x1340de,1,5),(0x1340eb,1,6),(0x13413d,1,7),(0x1340c8,1,8),(0x133eb0,1,9),(0x134214,1,10),(0x1340e3,1,11),(0x134347,1,12),(0x99d47,2,2),(0x1340f0,2,3),(0x134196,2,4),(0x1341e8,2,5),(0x133dc5,2,6),(0x13428a,2,7),(0x133fb7,2,8),(0x1343c5,2,9),(0x1345a3,2,10),(0x13401a,2,11),(0x133aba,2,12),(0xbcd02d5,2,51),(0x9a28f,3,3),(0x1341c8,3,4),(0x133f54,3,5),(0x133b75,3,6),(0x133f9c,3,7),(0x134249,3,8),(0x133fb3,3,9),(0x134367,3,10),(0x1342d6,3,11),(0x133e10,3,12),(0xee3d349f,3,51),(0x99fb1,4,4),(0x134242,4,5),(0x134435,4,6),(0x13415e,4,7),(0x133fff,4,8),(0x133f25,4,9),(0x134075,4,10),(0x133f48,4,11),(0x13434e,4,12),(0xe8f723,4,57),(0x99f00,5,5),(0x134050,5,6),(0x1340da,5,7),(0x134225,5,8),(0x134237,5,9),(0x133f8c,5,10),(0x13442f,5,11),(0x13421e,5,12),(0x9a2fe,6,6),(0x134269,6,7),(0x133f7c,6,8),(0x134490,6,9),(0x133cb5,6,10),(0x1340ca,6,11),(0x1341b9,6,12),(0x9a041,7,7),(0x1340a3,7,8),(0x1340ff,7,9),(0x133de7,7,10),(0x1340a4,7,11),(0x1342ee,7,12),(0x9a0ca,8,8),(0x1340a5,8,9),(0x134387,8,10),(0x134089,8,11),(0x133e38,8,12),(0x9a012,9,9),(0x133e87,9,10),(0x133fdb,9,11),(0x1344f4,9,12),(0x9a057,10,10),(0x13425b,10,11),(0x13415b,10,12),(0x99f75,11,11),(0x133df0,11,12),(0x99e36,12,12),(0x2938bd2f,12,47),(0x17601d,13,57),(0x25004d,15,47),(0xe2bec8f,17,36),(0x40adea5,21,47),(0x14a1f91e,23,35),(0x175af389,24,34),(0x8705210,24,35),(0x26c7dc7,24,40),(0x11446f16,24,46),(0x634af2b,24,50),(0x13e4777b,24,51),(0x1bc5fae,24,52),(0x19731db9,24,53),(0x1c28db34,24,55),(0x1317def,25,49),(0x97d3d95,29,47),(0x10863b76,31,46),(0x109049b3,31,51),(0x4e6fad,32,36),(0x1705bb2,32,47),(0x4446b65,32,51),(0xa45be13,32,53),(0x1530671,33,40),(0x20a00b2,33,47),(0xa215d1f,33,53),(0x28256beb,34,45),(0x351de29c,34,47),(0x184199e8,35,36),(0x1912b112,35,43),(0xa202ab36,35,49),(0x4b316fdc,36,44),(0x6cd7a66,36,47),(0xe767b1b3,36,49),(0x2b974fa5,36,54),(0x4f9c6dd,36,55),(0x78a87ab2,36,56),(0x990b80,40,44),(0x1150247,40,57),(0xa3badd0,43,49),(0x5453b51a,43,56),(0x37bf5d04,44,47),(0x38436ced,44,50),(0xa82ced1,44,51),(0x1ee8c49b,44,57),(0x97873e7,45,51),(0x158dc9bb,46,51),(0x21fab7c2,46,57),(0x74454d41,47,49),(0x10a813bb,49,50),(0x17e55801,49,53),(0x11ae3f7,50,54),(0x1c4c926f,51,55),(0x35dedbca,51,57),(0x17d0496e,53,55),(0x42fd85b5,55,57),(0x42e474ed,56,57),(0x109b7cee,57,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0xc192e6,![0,3,0,1,3,-4,-1,1,-1,0,-4,4,3]),(0x276fd,![2,-4,-2,40,-4,-2,-27,9,-9,-4,22,13,-12]),(0xf9d386,![1,3,0,3,0,2,2,-1,-4,-4,-1,-3,2]),(0x67d99,![1,22,-20,-21,40,-37,-20,1,5,30,-14,30,-18]),(0xa1181d,![2,-2,-1,4,0,0,-2,1,-3,1,4,3,-1]),(53997,![40,28,-5,3,-13,-6,2,-15,3,-10,3,-5,-9]),(0xbd7a3e8,![0,1,2,1,1,-2,-2,-2,-1,1,-1,4,1]),(0x168b42,![7,1,-40,-1,18,-22,8,13,-9,9,19,10,9]),(0x57a2996,![4,0,0,-1,0,0,1,0,0,-1,0,1,-1]),(99207,![10,-16,38,0,-8,-17,7,-8,15,-14,-14,19,40]),(0x32c6ac6,![4,-1,0,0,-1,2,3,1,-3,-2,2,-3,1]),(0x8ff20,![19,8,15,34,-16,-3,-40,-11,12,-21,33,3,-16]),(0x35cee,![3,-3,-32,11,15,-40,17,-5,4,0,33,2,19]),(0x282cf,![10,40,-38,12,39,-25,4,12,-30,-7,-6,-9,4]),(0x37e4b,![5,20,40,28,2,-16,-19,-24,-1,-25,-18,19,25]),(0x580aa,![40,-8,-4,25,-14,-5,-15,12,-4,-5,36,6,-9]),(0x13bf34,![12,8,23,-25,-15,-1,-14,18,-26,17,6,-39,40])]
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
theorem conclusion : AffineWireTree.Solves t15129 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15129

namespace W113Vega13.C00.N15130
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15130
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15130.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x21f37461ce4322d4870,0x1012010001111,[.raw 2 0x1df7f55 8 0x131020304013402]⟩,⟨2,0x172696ab5c4fb150a080,0x1001010100120,[.raw 2 0x1f777df 23 0x1320205360a350533052e02210220021d021a02190f13]⟩,⟨2,0xdfaee726847cb38ca48,0x1012010000111,[.raw 2 0x1df7fd5 8 0x131020134020304]⟩,⟨2,0x155ce4ea3dbed6dbd258,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13102012c020304]⟩,⟨2,0xf9c93c5df6aebfb5a98,0x1001010111002,[.raw 2 0x1f7757f 10 0x1360201350131012c06]⟩,⟨2,0x88e12d409752c8ed378,0x1001020111001,[.raw 2 0x1f7f57d 28 0x1360208812f0b2a03290b2707b6241e216e1f01be1d01dc180a9413]⟩,⟨2,0xf89c818372ec1367460,0x110101000112,[.raw 2 0x35ddfd7 10 0x1350131012c06013602]⟩,⟨2,0x1208cbbbb1874e1976c8,0x110101200110,[.raw 2 0x35ddfd7 31 0x50350182321931142f052e0a2c022a64243c233820161d0613019619013602]⟩,⟨2,0x79133bb5c2017b7b7f0,0x110121000110,[.raw 2 0x35ddfd7 28 0x8812f0b2a03290b2707b6241e216e1f01be1d01dc180a9413013602]⟩,⟨2,0x39b6d830bb30832f578,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0xb84350348f7ccf4cff0,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x428207081a5d6d39074,0x110101011021,[.raw 2 0x35ddd7d 23 0x5360a350533052e02210220021d021a02190f13013202]⟩,⟨2,0x2f12007f61b71e8cc54,0x110101211001,[.raw 2 0x35ddd7d 27 0x5360f3501280a240a23142204210c20021d04191e002d17013202]⟩,⟨2,0x2288df27799b753e3d0,0x1010010201111,[.raw 2 0x1df7f55 12 0x13102240223020308013402]⟩,⟨2,0x2dbf21a6bad17b12fb8,0x2011010000111,[.raw 2 0x3d77fd5 14 0x13102013601350132012e012c0a]⟩,⟨2,0x4e4e9e53e0b77dfad80,0x110021000110,[.raw 2 0x35fdfd7 24 0x12f0201af364b35032a02280196241e1d141a3c1801e111]⟩,⟨2,0x9e709ff0b47a2c61e50,0x2001010100110,[.raw 2 0x3f777d7 8 0x13202012e020004]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15130.length) := [(0x526326f568056ed1b2a0,11,26),(0xa8ec93ad5f9b048f838,13,47),(0x1751dc187975c804ad48,13,53),(0x12b21db093cb2abcb100,14,19),(0x27d263fd5ad58865380,14,25),(0xba3de82f4d6946f0e00,14,29),(0xe8b29b267bae09d5a8,14,44),(0x42f9b5189ee4cf25a6b8,14,51),(0x14fe6af1ff6af8a39350,14,53),(0xe9b45f6442e21cf1cb8,14,54),(0x58c5ab2aab36ab2deca0,17,36),(0x3faccd471da81b23b9c8,17,46),(0x7cc6e98368125926cc10,17,50),(0x3a437a1ad54d9247b838,17,51),(0x16d1f36fb004cf52c8d8,17,53),(0xf2c0ef9d51fd356cb50,18,18),(0x932c6fc73b91bd21540,18,29),(0x1da7b22a01859efa91e8,18,46),(0xcac3e622a1c004ad090,18,50),(0x22907ddf785577c80438,19,47),(0x16adf3b4e59a70253a70,21,51),(0x91ec80a901fef1aee30,22,34),(0x10b2a7cdde91813fc030,22,51),(0x10015413ca66c6e85b78,23,53),(0x8a438cda8c739bdd2c70,24,34),(0x1bd3907ec07f4e2ad690,24,36),(0x25a499a8b382228d4b8,24,40),(0x1d0232560f5d703d20,25,29),(0x343107434c927827428,25,46),(0x2f7b957a182b7a0d7eb0,25,50),(0x1f92e72fa48f5b3a6328,25,53),(0xfb4c696055a3659f650,26,26),(0x4f6f1cad16a6749402a0,26,35),(0x49cb8d3b92c14c6dc4b8,26,46),(0xc333ce2525b8b37e758,26,50),(0x669ee164d513fb079bf0,27,36),(0x84bfc2ba631e358bfb0,28,47),(0x11ff91631cf7e96eba0,28,50),(0x4aea7f3ce95a4982068,28,51),(0x103d27de6a861097bc90,29,29),(0xab1e4e289e18b1df770,30,47),(0x5414ce69b638eb844470,31,34),(0x4c6396fc5db7d4951f00,31,46),(0x1b4305326d7c090f9c08,31,51),(0x86c98a69be1d0b806a8,31,53),(0x1955840dd347db60cc90,32,34),(0xb99b99cd1e427f39ac50,32,35),(0xab3d6e8fdec3ae24d3c0,32,36),(0x3677d59ce4c2616021a0,32,51),(0xacf44ba75e2d18075ec,33,33),(0x5522f76b4410aeba64a8,33,46),(0x2dd06fc04132303b43a0,33,47),(0x1e58c62b2f88e1655b88,33,49),(0x14c7d763675b32cf6532,33,50),(0x29e4b4c5339fcc7bc140,34,45),(0x1041eeb5c0846c394be20,34,49),(0x1036ea1e0405edeed18,36,42),(0x11bd2bd4172abf513c318,36,49),(0x45a8ad8a8e9b9443e60,38,53),(0x8e8b26610d21ad90394,39,47),(0x17d57c8a4f882ff8ad,40,40),(0x77c04e9e13c5b1448f4,40,43),(0x2eee726e02b3ccacd43,40,50),(0x21389640d7afccbb740,40,52),(0x2dfac00014548af28ec,42,44),(0x173ee09a606d37d9c44,42,49),(0x38b2e1443e02185d1218,43,43),(0x1326ff496e8cf644f560,43,52),(0xdb6b6078a43bfc0a0f8,44,44),(0x6f787c1accd10649e5bc,44,46),(0x2579458fb038afb598f0,44,49),(0xaf4d0fbc0482f3cc73f4,45,49),(0x695fd71d5ff2fb2db250,48,51),(0x809a07878b80ce249a44,49,49),(0x1ac8608ff09312152868,52,52)]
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
theorem conclusion : AffineWireTree.Solves t15130 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15130

namespace W113Vega13.C00.N15135
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15135
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15135.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x5bd66d9bb0e68fb64997704a,0x1001010200110,[.raw 2 0x1f77fd7 23 0x13202053705360533052f1e241423021d081c14031413]⟩,⟨2,0x5ac569b2f33e9f714dea421a,0x1001010100120,[.raw 2 0x1f777df 21 0x13202013701360133012f06240423021d0c030411]⟩,⟨2,0x2c2709723a3c68d65682f52a,0x1001010101120,[.raw 2 0x1f7775f 23 0x132020304013701360133012f06240423021d04030411]⟩,⟨2,0x4bec5ed139f28362c719bcec,0x110101010021,[.raw 2 0x35dddfd 23 0x13701360133012f06240423021d040304110132020304]⟩,⟨2,0x61c61623272f7b251bc42aa2,0x110102000110,[.raw 2 0x35dffd7 8 0x134020133020704]⟩,⟨2,0x366d2a372ffb0966b58334de,0x110012000110,[.raw 2 0x35f7fd7 21 0x12f0205340a330a24021d02180217021602120f11]⟩,⟨2,0x62c075dadcc6a204d6c30de,0x1010010000211,[.raw 2 0x1df7ff5 10 0x13702012c0209020306]⟩,⟨2,0x4bd77b1e56cb84d72215ad4e,0x1010010001211,[.raw 2 0x1df7f75 10 0x137020304012c020904]⟩,⟨2,0x28a68d018dcd7787abe0458a,0x1001012111001,[.raw 2 0x1f7757d 8 0x133020704013402]⟩,⟨2,0x124871f83ba91240be9091be,0x2100100111100,[.raw 2 0x37df55f 14 0x13601340133022202030a012b02]⟩,⟨2,0x1e0a0dcc23c6537fcf96e2e8,0x1001102111001,[.raw 2 0x1f5f57d 21 0x5340a330a24021d02180217021602120f11012f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15135.length) := [(0xdd2c748781a8889b87e9a904,3,26),(0x3a6c27914b8302e3a4b79b76,3,38),(0x13ce0f1edefa73698d68b48f0,9,16),(0x2309bac7c40e8251f77d7920,9,41),(0x62f82da29cdd95cf3dd372d0,13,53),(0x986861b9b88ba7e712703080,14,34),(0x16f6a22545e0c6b05a7e9e458,14,36),(0x11e1799ae061c0a2d062aa66,14,55),(0x3fea8b33478b9470a9d7865a,15,54),(0x211ad39cba478d6a18b85c64,16,49),(0x3232c640b8d54d847be43788,17,46),(0x48560d1322ca656bb0349cac,17,52),(0xdda2363b8472a2ba0f9f3918,18,46),(0x590e9c436808056e4aa580b4,19,51),(0x6517aa9389560eb9bc0415e0,19,54),(0x5fcdc0f63be0081488d8a72,20,47),(0x25b5d682f81c2a7cb70c772,20,53),(0xb195d1520535a31f2bb90d0,21,47),(0x3b49c012d966f5299b461e44,22,53),(0x89f2c320cf60896f83d1f8,22,55),(0xa28f1078764ffb4affb48b0,23,40),(0x2f1e5a022d4a55505747f144,23,47),(0x1215a9170d9e47484972bbec,23,51),(0x7339508ecbf2583fdaf09d3c,24,30),(0x11866ee02a565705a02cf8508,24,36),(0x199649a31e32f34c653df76,24,40),(0xdb3c46002c9246fe1f02ff0,24,41),(0x1b4f3c5550c0dda7b48e89a0,25,29),(0x192fcae6c8e993694d1ad69a,25,45),(0x9c9a9ebc4210ce01dd77f6a4,25,49),(0x2d6ccbed11bc9cb2c5fffa7e,25,51),(0xae257f5d35cd8503b8c7b7e,25,53),(0x4248f3c1b086ead3ce2b3f40,25,54),(0x2fb74bc1b038579ecef29bc,26,26),(0x15793cd159e67473bf31f7d54,26,34),(0x2666f77e180eb4abecf70b2d4,26,35),(0xc9eb29b49cfd5dd732cbe176,26,46),(0xdee24510158078ea9dc1ecb2,26,53),(0x451c20594678567b8761fb14,26,55),(0x61c0b4bcec9af0da4092337c,27,29),(0x3fdc369430f4d077f2146ee0,27,34),(0x1864ca86dfda3f1229e0bffc,27,36),(0xb2eb1c1a864e74f876c0908a,27,46),(0xdfc7be03df81ff00c5d2a894,27,47),(0xc28af91de085650c8d6d4b0,28,30),(0x9a1f409b38c57cf27ede29a,28,40),(0x941f1a5b1d270a2ea8d9972c,28,46),(0x372e04a92ad5dca359d085d0,29,29),(0x539910e5a2f0d3ea8cafb38,29,41),(0xb5e2109d9b0e9ab8a654742,29,44),(0xbdd7406edadf75cba9252594,31,35),(0x5177ff62c26d453adaa8466,31,40),(0x1093dd67a44350cb74476d80,31,47),(0xcb21e30854277abceba33cbc,31,55),(0xa427ad3500338081719dcc4,32,32),(0x2a1caf939a7863a648be7a78,32,52),(0x1d8d20792549f33cc451492c,33,33),(0x8e636dcd7c182d27eddaea4,33,46),(0xbe15fd029873696072e3c1b6,33,47),(0xad05ac0eeeb3cf83248a1d8,33,51),(0x12cf2712144b07e36697cc368,33,54),(0x135bc85c47fc679bef3974cb2,33,55),(0x4cc6c0a6ef734e2fbf732330,34,38),(0x5d3321bbb1bc7dd6c9b297f2,34,42),(0x12c8b39e1ce10ae42ea11f60,36,38),(0x1238410529d66b2d4db4ba3d,38,47),(0x195c5c0b4d84d42acc6509da,39,47),(0x3a0f97e386097dfb72d190d,39,50),(0x1bbccb4668d2720a39713425,39,51),(0xf4b51234e1d23b504d2b344,39,53),(0x56c754492a43d6dc2d875,40,40),(0x1632374a185ab56bc2f1681c,40,55),(0x1aa4d2b55bde645fc0df65d2,41,47),(0x237814fec71e123372f7a2dc,41,51),(0xed7fd40f93873c3e106594,41,53),(0x57394c45f62fb230e9a4861,41,54),(0xf5d0d32cc377c46cf57110f,42,47),(0xbb2090df61ae6165a992ec4,42,55),(0xf94d28b689eae48dc7349f5c,44,52),(0x4baf7178a1d2822d8241a3fd,54,54),(0x34e2df8134d7175f5fc2f475,55,55)]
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
theorem conclusion : AffineWireTree.Solves t15135 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15135

namespace W113Vega13.C00.N15137
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15137
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15137.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 7 → CachedRows.Data := ![⟨2,0x7a2a1,0x110102000110,[.raw 2 0x35dffd7 8 0x134020133020704]⟩,⟨2,8485,0x2001010100110,[.raw 2 0x3f777d7 8 0x13202012e020004]⟩,⟨2,0x2c6ce,0x1010010200111,[.raw 2 0x1df7fd5 10 0x1310224022306013702]⟩,⟨2,0x33255,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13102013702]⟩,⟨2,36315,0x2100100111100,[.raw 2 0x37df55f 14 0x13601340133022202030a012b02]⟩,⟨2,7134,0x1001012111001,[.raw 2 0x1f7757d 8 0x133020704013402]⟩,⟨2,56224,0x1001102111001,[.raw 2 0x1f5f57d 21 0x5340a330a24021d02180217021602120f11012f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15137.length) := [(2170,0,0),(3983,0,1),(4042,0,2),(3940,0,3),(3997,0,4),(3741,0,5),(3731,0,6),(3973,0,7),(3648,0,8),(3720,0,9),(4114,0,10),(3917,0,11),(4088,0,12),(0x2a1b2,0,29),(0xe72f4a,0,36),(0x8df1f,0,46),(0x23cb30,0,56),(2149,1,1),(4917,1,2),(3913,1,3),(4608,1,4),(3700,1,5),(3838,1,6),(2724,1,7),(3677,1,8),(3005,1,9),(4407,1,10),(3200,1,11),(4021,1,12),(2213,2,2),(3986,2,3),(4429,2,4),(3650,2,5),(3772,2,6),(2813,2,7),(2902,2,8),(3782,2,9),(3198,2,10),(4453,2,11),(4402,2,12),(0x33ee59,2,34),(0x400e6,2,47),(0x12a136,2,56),(1986,3,3),(4009,3,4),(3945,3,5),(3859,3,6),(3787,3,7),(3782,3,8),(3788,3,9),(3850,3,10),(3825,3,11),(4034,3,12),(0x1b9fb,3,43),(83124,3,46),(87544,3,52),(0x3c09a0,3,53),(2217,4,4),(3936,4,5),(3872,4,6),(3208,4,7),(2747,4,8),(3765,4,9),(3047,4,10),(4170,4,11),(4431,4,12),(2033,5,5),(3988,5,6),(4143,5,7),(3700,5,8),(4054,5,9),(3696,5,10),(3923,5,11),(3992,5,12),(1988,6,6),(4121,6,7),(3640,6,8),(4024,6,9),(3683,6,10),(3914,6,11),(3922,6,12),(2837,7,7),(4495,7,8),(4415,7,9),(4361,7,10),(3790,7,11),(3543,7,12),(2731,8,8),(4902,8,9),(3931,8,10),(4816,8,11),(3128,8,12),(0x1c953b,8,54),(1708,9,9),(5034,9,10),(2871,9,11),(3450,9,12),(1424,10,10),(5371,10,11),(3804,10,12),(1235,11,11),(3541,11,12),(2177,12,12),(0x1dc9ae,14,34),(0x29825,14,47),(63347,19,47),(4198,19,54),(0x252d9,21,47),(0x1e52d,21,56),(0x55744,23,34),(0x81c19,24,46),(0x2e5ac,25,35),(0x3b02d,25,56),(0x19e4a4,26,34),(0x2ff71,26,35),(0x73981,26,46),(0x97824,26,47),(49526,26,49),(0x259a5,26,53),(0x32152,26,56),(0xc5c54,28,36),(5716,29,40),(0x13e1be,29,45),(0x727ff,29,49),(0x1393b6,29,51),(0x2ae51,29,53),(0x450b2,29,54),(0x7ac95,31,46),(0x5db86,31,49),(0x5b5fb,31,54),(0x1207df,33,34),(26578,33,49),(0x680da,33,56),(28336,34,40),(0x156676,34,45),(0x196dd7,34,49),(0x6ee10,34,51),(0x2188f,34,54),(0x4d63e4,35,36),(0xcbdf2,35,53),(0x19cab7,36,45),(0x1d146f,36,49),(0x4b0365,36,51),(0x28bca,36,54),(0xe7d2f,36,56),(0x10f292,43,45),(0x5846a,44,56),(82740,45,52),(72791,45,53),(0xc88fd,45,56),(0x254080,47,48),(0xea362,47,49),(0x37ad2,47,50),(0x179122,47,52),(0x138aed,49,49),(0xcdc46,49,56),(0xaf65e,50,54),(0x3c3c6b,51,53),(0x13f631,51,56),(0x25100f,52,54),(0x373d6,52,56),(4507,53,53),(0x14dae0,53,54),(0x897a2,54,54),(0x3c163,54,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(656,![4,24,23,4,30,-8,-8,-40,-20,-14,1,4,6]),(188,![4,-18,15,-1,7,4,4,2,13,-29,32,-40,-1]),(2132,![6,1,-29,0,11,5,5,40,-12,-8,-2,-6,6]),(241,![22,-11,-11,0,-13,-14,-14,14,40,3,36,8,-16]),(39732,![1,0,-3,0,3,-1,-1,4,-2,1,1,2,-1]),(1342,![1,16,30,3,-4,-8,-8,-40,13,-13,4,-7,3]),(11224,![2,0,2,0,2,0,0,1,-4,-2,0,-2,2]),(1649,![22,-1,16,4,17,3,3,8,-40,-21,0,-16,25]),(422,![1,1,-39,3,40,-3,-3,21,-32,-6,21,13,12]),(836,![0,1,-20,-4,-26,11,11,32,-11,18,-40,14,10])]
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
theorem conclusion : AffineWireTree.Solves t15137 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15137

namespace W113Vega13.C00.N15138
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15138
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15138.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 6 → CachedRows.Data := ![⟨2,0x3916ede8c2ec9c,0x1001010200110,[.raw 2 0x1f77fd7 10 0x132020138020a020306]⟩,⟨2,0x33edf9f7a167ac,0x110102000110,[.raw 2 0x35dffd7 8 0x134020133020704]⟩,⟨2,0x1924b0a406c740,0x1010010200111,[.raw 2 0x1df7fd5 10 0x1310224022306013702]⟩,⟨2,0xc6f5c69abc9d0,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13102013702]⟩,⟨2,0x95b543dc3a88c,0x110101211001,[.raw 2 0x35ddd7d 10 0x138020a020306013202]⟩,⟨2,0x8a99ebd49f85c,0x1001012111001,[.raw 2 0x1f7757d 8 0x133020704013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15138.length) := [(0xdce870ade8fca4,0,46),(0xa500ec0ae5073a,1,54),(0x7b125d40b84950,2,46),(0x435f317c4fe890,3,24),(0x2142f668422a08,3,25),(0x14d8338fd8a1418,3,26),(0x427741178efaf0,3,29),(0x2f61072b1923588,3,46),(0x2ff61e87ee24df0,3,50),(0x8ff97e9db5e032,3,53),(0x14d04861c4373b8,3,54),(0x790d3902e0a8a0,14,34),(0xa5cd868af4cb6,16,54),(0xf9612f2f0e538,21,34),(0x56a29a43b93c4c,21,47),(0x265142b593fc28,22,34),(0x1f139f423c6acc,22,47),(0xac402c3a40580,24,24),(0x165fe9e4f34478,24,29),(0xfcb096ec36a7c8,24,34),(0x5b369a32388138,24,43),(0x6676580be67f4,24,46),(0x187bc0e529b014,24,47),(0x8f8b5cbc2bba4,25,50),(0x392b5fa8deabae,25,53),(0xa2d8b79e5951d8,26,34),(0x98494cfef43530,26,35),(0xae06513dfe45f0,26,43),(0x5555d8b822074,26,47),(0xc6ea729f0c832,26,53),(0x176502289f092e,26,54),(0x29350d8d664b50,27,34),(0x93f689fe979ec,27,47),(0x7e76da74f100,29,29),(0x6558e11a1fe0,29,43),(0x43c0ff8d171efc,29,47),(0x504c237876e368,29,49),(0x283ed051c1bc8,29,50),(0x545a7b91b489c4,29,51),(0x1c9eb7f4419aa8,29,53),(0x16ae48a631dc10,31,31),(0x7bb1559005fd8,31,36),(0x1d5f25a48d554,31,40),(0x207acd580ba4d0,32,34),(0x11090df9fbdd6e0,32,36),(0x2abccc7b762148,33,34),(0x6df2f11cb605a8,33,35),(0x4681f0aadb4a44,33,47),(0x7c359f396d7272,33,49),(0x85ca5615cc6224,33,54),(0x19438f537d7baa4,34,45),(0x220c6005894d5ae,34,49),(0x9da36c33e56e84,34,51),(0x2eebb068b32814,34,56),(0x3e0f3bbcf8e2c,36,40),(0x2965d2784fd5b0,36,45),(0x427c6ef8fa653a8,36,49),(0x2ab8d81f952b35c,36,51),(0x1545351e14f02dc,36,54),(0x2093c04e006f28,36,56),(0x24eb7f8ffa9c4,38,47),(0x121229a54f08,39,47),(0xd5f2a0be73e2,40,40),(0x53ad5981b41dc,40,56),(0x7b2bf9490f2f32,43,49),(0x226076ca790694,43,50),(0x4db2edf253b5bb,43,53),(0x121af97f290af72,45,46),(0x7fa62cb5e3094c,45,49),(0x15c9e24274eba7d,46,49),(0x9197a227744f1c,46,50),(0x7ca2cf6dc7414a,46,51),(0x52d96337312ec0,46,54),(0xd2d56747e6dd7a,46,55),(0x2cfce64a1df6,47,47),(0x66bc404ea59883,47,49),(0xd56b9ada282263,49,49),(0x7769126027da37,49,56),(0xaf36d8a071f700,50,50),(0x43be951f295c50,50,53),(0x16ec19901e4a810,50,54),(0xe723d4c04e2b4,53,53),(0x486530c3e99601,54,54),(0x8f91597eec8abc,54,55),(0x637ddecd922dbc,54,56),(0x5868fe0f2278,56,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t15138 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15138

namespace W113Vega13.C00.N15141
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15141
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15141.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x11725de1086578d8,0x1001010200110,[.raw 2 0x1f77fd7 16 0x132020138012e012c0222020302000c]⟩,⟨2,0x588003d2cdb8ed8,0x11012000011,[.raw 2 0x3d77ff5 10 0x13802012c020c020306]⟩,⟨2,0x6b16b423ca005f0,0x1001010200111,[.raw 2 0x1f77fd5 16 0x1320200040138012e012c022202030a]⟩,⟨2,0x1fc4bb19f377678,0x21011000011,[.raw 2 0x3f75ff5 10 0x13802012e0222020206]⟩,⟨2,0x7b6b8ee608ceb10,0x110012000110,[.raw 2 0x35f7fd7 31 0x12f0205360534018c3305311930012a7824161d18180c170a140e1201af19]⟩,⟨2,0x8ba30cf6cf2f258,0x110102000110,[.raw 2 0x35dffd7 25 0x134020a38053519330f2f052c01281424081a04180a032315]⟩,⟨2,0x77a77775191a38,0x1101010200011,[.raw 2 0x1777ff5 29 0x1350222041438143705361433052c32240a2204211220021a06182817]⟩,⟨2,0x264fb45dfadd218,0x10101211100,[.raw 2 0x3dddd5f 29 0x1438143705361433052c32240a2204211220021a061828170135022204]⟩,⟨2,0xbf997bd9885bd0,0x1001012111001,[.raw 2 0x1f7757d 25 0xa38053519330f2f052c01281424081a04180a032315013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15141.length) := [(0x2bf744ae0414c70,0,40),(0x3ce5b0909382450,1,26),(0x488449ba4723fba0,1,55),(0xac94b41e9bd0afc0,2,36),(0x71c18f9d5b71280,3,13),(0x7e881c7ffb788e0,3,15),(0x1f2363c72fa6e1d0,3,24),(0x10fd954671f16c50,3,49),(0x32c0284acc53636c,3,53),(0xc56e4158356bca8,4,24),(0x4990f383de35180,11,31),(0x47dc3ecbf76ab000,11,36),(0x504f138c3261528,13,56),(0x7f4579b2309ce1b0,14,34),(0x198049e2c9bc72a0,14,36),(0x2c860b53182546f2,14,46),(0x17aeefcc0fec090,15,36),(0x34099ff273cea70,15,46),(0x3c8ad2413719ba0,16,26),(0x1003550740fc2ba0,17,36),(0x8b9b3565d0b6bc4,17,53),(0x34e1eeb0f2ceeb6,18,46),(0x81e27bcffaa4808,21,47),(0x2f7de1d881dbc08,24,24),(0x27a511277022228,24,29),(0x836ad32951c110b0,24,34),(0x1fbf85a4c3f19ad8,24,36),(0x35601ec1874a4fe6,24,46),(0x207e81986e50b258,24,47),(0xfc11228d1783944,24,53),(0x3381b44f8af74638,24,56),(0x36692220ede16e8,25,51),(0x63401eaeeb29d90,25,55),(0x93d8d67d6eb5970,26,26),(0x45c1c6b0bcdf090,26,29),(0x1077c1327c265d20,26,34),(0xf1b9198caf9ab90,26,36),(0x21ad093f42f5ce,26,46),(0x21a0f2f946090228,26,53),(0x1060efdf1e5e6a38,26,55),(0x10a827f6f76a80,29,29),(0x33e1be444e738f0,29,51),(0x22f81d473119c7b4,29,53),(0x4d4fe4a6e57d358,31,45),(0x152310524413446,31,46),(0x224f140470d18cc0,32,34),(0x12e6c3094b6590d0,32,46),(0x23e6fb9d041e148,32,47),(0x48288cab05192f0,33,34),(0x3c279c75a9c0e58,33,45),(0xa4fa69212e22ad0,33,46),(0xc2220c2168d0c58,33,47),(0x3147ac78c5d310e0,33,55),(0xf7d7e0bcd9cb18,34,38),(0x4817ef9843edf98,34,40),(0xee88484d8298898,34,51),(0x8734b2bed4d9e20,35,51),(0xba296d536c16768,36,44),(0xacac2317eadeacf0,36,49),(0xabedbf029a28230,36,51),(0x268f00bf32d50,40,40),(0x27f950c70497b25,40,46),(0x571fddad99873ac,40,56),(0xd2670e76d0645c,42,46),(0x87b043e839a7d80,44,44),(0xb6063d196b3268f,44,46),(0x44f098bfcc208f00,45,45),(0x3194f66913669f5c,46,51),(0xa222447589b1960,47,47),(0xd8fd2892adc5730,47,52),(0x428a7355918de7a4,47,55),(0x711dda91ddb49f0,48,53),(0x1c8b8cb8bf7f5574,50,53),(0x49ee4f601f7cc7dc,50,55),(0x56f9d3ea4fa9534,51,51),(0x1c0245da33fc2850,51,52),(0xedbbe749a514b4c,51,54),(0x26feba7924d2ceea,53,53),(0x1e7542eade950f84,53,54),(0x3c43c2959a5c5a18,53,55),(0xdc210301da28d98,54,55),(0x1d047d06c2a757a8,55,56),(0xe6e6b78ab543470,56,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t15141 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15141

namespace W113Vega13.C00.N15144
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15144
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15144.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x85b3f9329a3e85077c6da,0x110201000011,[.raw 2 0x35fdff5 22 0x13a02012a01290128012701261421141a461801af11]⟩,⟨2,0x85e4bd67c55ab20354686,0x1001010100120,[.raw 2 0x1f777df 12 0x13202013a01390133020408]⟩,⟨2,0xf46558fc3aa0e268e7f6,0x110012000111,[.raw 2 0x35f7fd5 23 0x12d020f3a05390f330532052f052e0a23021d08180a13]⟩,⟨2,0x3d41f52ea696b43d5e660,0x1001010101120,[.raw 2 0x1f7775f 12 0x1390133013206013a020404]⟩,⟨2,0x2336127a035afc1511a4e,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013a02]⟩,⟨2,0x5e5ab72729ce1ad01b74,0x1001010111120,[.raw 2 0x1f7755f 29 0xa390538053605330a320a2f0a2e0a23041d081a021906181919013a02]⟩,⟨2,0xaf3df09fabe1eb312d46,0x1001012111100,[.raw 2 0x1f7755f 30 0x2893301f02f012707261421141f281a1e1960180a150a1102ed17013a02]⟩,⟨2,0x557528197f9fed9ded704,0x110102000011,[.raw 2 0x35dfff5 30 0x13a0202893301f02f012707261421141f281a1e1960180a150a1102ed17]⟩,⟨2,0x1e94e56adc2c913e3e40a,0x110101010021,[.raw 2 0x35dddfd 12 0x13a02040401390133013206]⟩,⟨2,0x97d108d946f19110577ea,0x110011000120,[.raw 2 0x35f5fdf 23 0x12f020f3a05390a330532052e0a22021d041a04180a13]⟩,⟨2,0x2bcb89e544e9a0badc826,0x2100100111100,[.raw 2 0x37df55f 6 0x13802012b02]⟩,⟨2,0x1e19ba43bcaa0967f5926,0x110102000110,[.raw 2 0x35dffd7 8 0x134020133020704]⟩,⟨2,0x3545c19bcde8fa623b3f8,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013802]⟩,⟨2,0x47e82ffa49c383f0cff4,0x1011010000211,[.raw 2 0x1d77ff5 10 0x1310201390133012c06]⟩,⟨2,0x127cc42a58ea0764b399e,0x1011010001211,[.raw 2 0x1d77f75 10 0x1390133013106012c02]⟩,⟨2,0x5f55b54df6ce65b8de26,0x1011002000011,[.raw 2 0x1d7fff5 16 0x13a013701330601390133012c020708]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15144.length) := [(0x1f8975e11010a274bed0c,3,39),(0x1638b56e2d66930aaecc4,11,26),(0x56159c0637c4e72293d64,13,13),(0x22d41e798e33163dfa246,13,57),(0x9067a50f3d6fc5c753b38,14,46),(0x1d1b12dc9a9f0c1318b52,14,53),(0x17e9a511e42bddb35192e,14,56),(0x5126d37185456b8cac9d4,15,45),(0xaa02dca9e498b72f13a64,15,49),(0x7134af2a0ae0f2dc3f446,16,56),(0xced99cdb09d4a5c28284,17,35),(0x7c6b7aaeee325d3febce8,17,47),(0x750da61ff4232f3d6b13a,17,53),(0x127eb7c1e9c41733d824,17,57),(0x1a42d0f1247b320f6b6ac,18,35),(0x15982920aa344a8878c1e0,18,56),(0x9ce87cc3c176d6b6b4c2c,20,47),(0xced1cc122cdb6b0cb1e1e,21,51),(0x52bf06e61421f796072c0,21,58),(0x6fb1f05bdcfba84ca4520,22,26),(0x1b7fe095132cfdfefbd93c,22,45),(0x50452f8825e4ab1d2242,23,40),(0x8be496fcf7a45f7df8548,23,47),(0x156a5afb873ebc24b1b562,23,55),(0x3eebd81bebcbde85c1dec,23,58),(0x30156d64f1c0dfc9bfbf8,24,24),(0x295fbe7be16fee4bc194e,24,38),(0x3599120d6c09bf793b20,24,39),(0x2093cc24bd6df40f6fb34,24,40),(0x3b774d7ed274cb123926c,24,44),(0x43b996a7c952472d3c944,24,47),(0x4fe0ae691abafb15298f0,25,28),(0x8506a002801a037ea78d8,25,51),(0x55cca483a5df5c8a2bece,25,55),(0x11c1abe8e44df62e7ebf58,26,34),(0x1255d935b8f116921b80,26,40),(0x69dbb0588d10ae07dd8a,26,49),(0x7bf7ceffea9f6047c0bd8,26,56),(0x2b421411a4b0264338f9e,26,57),(0x19a959a0ac0e5aa367ac08,27,34),(0x7398845727e3f6e141ac0,27,46),(0x185c00511d615893c778c6,27,58),(0x250e0282f4018015cf4a,28,40),(0x84005f460a64b8f3fc6c6,28,46),(0x833fad75085c3bc7325e4,28,53),(0x2ca5947026add211cc7e8,29,29),(0x54d17be66889a29889c,29,47),(0x75e39ea1b81c499d86fba,29,53),(0x5fade897f3999f2be9c9c,30,55),(0x415cf96ed07afa9d5222,31,40),(0x1e759157e565f292714e2,31,46),(0x28d904e3f0c1d2c6af7e,31,49),(0xfc9ae68794f7d89897618,33,35),(0x46832ae9daddaa4a71be,33,40),(0x9c55cb9e0c5cb9d835136,33,45),(0x17abeabf29e1be7ef3e750,33,46),(0x9a972964a925d926357da,34,38),(0xfa5c1b9c01c076595e6a,34,39),(0x4b6928d0da09377f93e52,34,42),(0x12d209e5546c29abccf1a,35,39),(0xf8970af9c0a6f08204c3,38,46),(0x19d71d77aa5c013a730dd,38,47),(0x5bdae7082ef632dc3e9e,38,57),(0x541e584a934383d920028,38,58),(0x36951aae2ab614c4f846e,39,51),(0x1d1c8dc9a4b7069d6968c,39,55),(0xeaadbf8d0fef5179fb,40,40),(0x409c82c031b5926b90a1,40,49),(0x1bc0246f463b9d393331b,40,51),(0x1eac84c56464a99cc7cad,40,54),(0x17b748c36b10962fcf8f7,41,51),(0xf6ab0b7395e16811c2fd,41,55),(0x1e3c763e4fa3375bc5b8b,42,47),(0xeac9a3ae28649df2ff4,45,49),(0x38efa362f0c4f77f3efb6,56,56),(0x17c7c84daeeba7e96c3ab,57,57)]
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
theorem conclusion : AffineWireTree.Solves t15144 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15144

namespace W113Vega13.C00.N15145
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15145
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15145.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,75499,0x1001010111201,[.raw 2 0x1f7757d 8 0x13a020004013402]⟩,⟨2,0x1923e,0x1001010111200,[.raw 2 0x1f7757f 8 0x13a020134020004]⟩,⟨2,0x23b5c,0x110102000110,[.raw 2 0x35dffd7 8 0x134020133020704]⟩,⟨2,0x443a9,0x110101000210,[.raw 2 0x35ddff7 8 0x13402013a020004]⟩,⟨2,0x1bd99,0x2100100111100,[.raw 2 0x37df55f 6 0x13802012b02]⟩,⟨2,31213,0x110012000110,[.raw 2 0x35f7fd7 31 0x12f0205360534018c3305311930012a7824161d18180c170a140e1201af19]⟩,⟨2,8557,0x2011010000110,[.raw 2 0x3d77fd7 10 0x1370201330224020b06]⟩,⟨2,77957,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013802]⟩,⟨2,0x1c5cc,0x1011010000210,[.raw 2 0x1d77ff7 12 0x1370201390133012c020008]⟩,⟨2,47823,0x1011010000211,[.raw 2 0x1d77ff5 10 0x1310201390133012c06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15145.length) := [(13916,0,0),(28140,0,1),(27516,0,2),(27652,0,3),(28383,0,4),(27982,0,5),(27967,0,6),(29022,0,7),(28576,0,8),(29456,0,9),(28153,0,10),(28781,0,11),(27770,0,12),(0xee888,0,45),(0x44e65,0,57),(14079,1,1),(28030,1,2),(28278,1,3),(28297,1,4),(28367,1,5),(28412,1,6),(28210,1,7),(28238,1,8),(28422,1,9),(28397,1,10),(28147,1,11),(28006,1,12),(14128,2,2),(28806,2,3),(28709,2,4),(28637,2,5),(28652,2,6),(27744,2,7),(28020,2,8),(28286,2,9),(28437,2,10),(27913,2,11),(27726,2,12),(14221,3,3),(28643,3,4),(28250,3,5),(28233,3,6),(27880,3,7),(28116,3,8),(28058,3,9),(27663,3,10),(28395,3,11),(28386,3,12),(0x3ea825,3,46),(0x143fba,3,53),(14026,4,4),(28473,4,5),(28424,4,6),(27759,4,7),(28037,4,8),(27569,4,9),(28400,4,10),(27824,4,11),(28403,4,12),(14075,5,5),(28135,5,6),(28099,5,7),(28169,5,8),(28129,5,9),(27807,5,10),(28403,5,11),(28417,5,12),(14076,6,6),(28078,6,7),(28174,6,8),(28098,6,9),(27814,6,10),(28408,6,11),(28400,6,12),(14376,7,7),(28504,7,8),(28410,7,9),(28573,7,10),(28335,7,11),(28414,7,12),(14151,8,8),(28268,8,9),(28481,8,10),(28240,8,11),(28284,8,12),(13807,9,9),(28543,9,10),(28014,9,11),(28866,9,12),(0xe3b1a,9,53),(13641,10,10),(28970,10,11),(28703,10,12),(13942,11,11),(28165,11,12),(0x3662d9,11,36),(0x91dec,11,53),(13773,12,12),(67006,13,51),(0x41476,13,57),(0x1c573,14,57),(0x1d949,19,47),(81652,21,57),(46875,23,34),(22835,23,46),(5598,24,40),(0x24f4e,25,35),(9782,25,40),(0x1ba63,25,46),(0x5bf66,25,47),(0xc5cb8,25,51),(80319,25,54),(0x2fd51,25,55),(0x1a502b,26,34),(0x41573,26,46),(9562,26,47),(17331,26,53),(0x2b988,26,54),(0x3a95f,26,55),(0xfb976,28,34),(48034,28,36),(0x2b491,28,46),(21085,28,57),(0x1d178,29,35),(14604,29,40),(0x389b5,29,47),(0xd26a6,29,51),(0x4fd25,29,53),(0x44619,29,55),(90200,31,46),(56842,31,57),(0xdc683,33,34),(0x2306d,33,53),(53727,33,57),(0x2933cf,34,44),(0x7b3df,34,45),(0x40d6b7,34,58),(0x18b29a,35,43),(0x165ed6,35,46),(0x219bcf,35,53),(0x12bab2,35,54),(0x153367,35,57),(0x209ae,36,40),(0x2f846,36,45),(0x182e7a,36,47),(0xb8cb4,36,48),(0x165475,36,52),(0x175aba,36,54),(41068,40,55),(8577,40,57),(0x71dc0,43,51),(0x149306,44,46),(19290,44,57),(0xd2f2c,45,57),(61658,46,47),(0x186a4,46,54),(0x33157,47,50),(0x1e924b,47,52),(0x143172,47,54),(0x282b7,47,55),(0xe1036,51,57),(27059,52,53),(63498,53,55),(0x594cb,53,56),(0x1438c3,53,58),(0x3bd2e,55,55),(24820,56,56),(0x12fc34,57,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1574,![15,18,-7,9,40,-15,-15,9,-24,-5,12,0,-3]),(801,![40,4,9,9,-23,5,5,-10,-5,-38,19,-20,19]),(1417,![7,12,24,-17,3,-16,-16,1,3,-10,-40,20,31]),(1068,![38,-1,-37,-32,-23,-14,-14,40,18,24,14,13,5])]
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
theorem conclusion : AffineWireTree.Solves t15145 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15145

namespace W113Vega13.C00.N15147
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15147
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15147.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x13a58228,0x110101000210,[.raw 2 0x35ddff7 8 0x13402013a020004]⟩,⟨2,0x5ebc67d,0x110102000110,[.raw 2 0x35dffd7 8 0x134020133020704]⟩,⟨2,0x5c33399,0x1001010111201,[.raw 2 0x1f7757d 8 0x13a020004013402]⟩,⟨2,0x2005bc7,0x110102001110,[.raw 2 0x35dff57 10 0x1340203040139020704]⟩,⟨2,0x6011073,0x1001010111200,[.raw 2 0x1f7757f 8 0x13a020134020004]⟩,⟨2,0x62286ae,0x2100100111100,[.raw 2 0x37df55f 6 0x13802012b02]⟩,⟨2,0x30433a8,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013802]⟩,⟨2,0x539ea96,0x2011010000110,[.raw 2 0x3d77fd7 10 0x1370201330224020b06]⟩,⟨2,0x5e43c9c,0x1011010000210,[.raw 2 0x1d77ff7 10 0x13702012c0203020006]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15147.length) := [(0x7211e,0,0),(0xe4189,0,1),(0xe4224,0,2),(0xe41db,0,3),(0xe4130,0,4),(0xe436b,0,5),(0xe4376,0,6),(0xe42eb,0,7),(0xe44ab,0,8),(0xe4384,0,9),(0xe4300,0,10),(0xe4311,0,11),(0xe42a6,0,12),(0x28b7bb3f,0,36),(0x352b84b5,0,55),(0x72152,1,1),(0xe4365,1,2),(0xe448e,1,3),(0xe41e1,1,4),(0xe4406,1,5),(0xe432f,1,6),(0xe425a,1,7),(0xe423b,1,8),(0xe42a0,1,9),(0xe41a9,1,10),(0xe4258,1,11),(0xe43fd,1,12),(0x721d7,2,2),(0xe43c1,2,3),(0xe42b2,2,4),(0xe434b,2,5),(0xe4296,2,6),(0xe4291,2,7),(0xe41de,2,8),(0xe4273,2,9),(0xe4238,2,10),(0xe421b,2,11),(0xe434c,2,12),(0x72244,3,3),(0x16f7ffd5e,3,4),(0xe4360,3,5),(0xe439e,3,6),(0xe4160,3,7),(0xe412e,3,8),(0xe4238,3,9),(0xe417b,3,10),(0xe4284,3,11),(0xe43a7,3,12),(0x12816877,3,14),(0xb21ecdc,3,40),(0x112a17f16,3,45),(0x38502ace,3,57),(0x71fcd,4,4),(0xe43ef,4,5),(0xe441c,4,6),(0xe4235,4,7),(0xe44e8,4,8),(0xe43a3,4,9),(0xe424c,4,10),(0xe42a5,4,11),(0xe42ee,4,12),(0x3a910159,4,34),(0x72114,5,5),(0xe4265,5,6),(0xe4297,5,7),(0xe418d,5,8),(0xe424b,5,9),(0xe42af,5,10),(0xe42f2,5,11),(0xe42c5,5,12),(0x7215d,6,6),(0xe42ca,6,7),(0xe41ca,6,8),(0xe4276,6,9),(0xe42f8,6,10),(0xe4331,6,11),(0xe4300,6,12),(0x72192,7,7),(0xe4413,7,8),(0xe4340,7,9),(0xe4357,7,10),(0xe42e2,7,11),(0xe4223,7,12),(0x721a3,8,8),(0xe42ff,8,9),(0xe447c,8,10),(0xe4333,8,11),(0xe41b0,8,12),(0x7216b,9,9),(0xe437b,9,10),(0xe4308,9,11),(0xe4263,9,12),(0x72198,10,10),(0xe4337,10,11),(0xe4262,10,12),(0x72173,11,11),(0xe42b7,11,12),(0x80d91d0,11,29),(0x16f97ad30,11,36),(0x5d503685,11,53),(0x72187,12,12),(0x3766fa1,13,47),(0x7eeca4e,13,55),(0x17b6f0d,17,46),(0x7999e82,19,47),(0x16247ecd,21,47),(0x313cd74,23,34),(0x703647b,23,55),(0x9b5f29,24,40),(0x3f3fe9d,24,56),(0x2f7b02d,24,57),(0x5bc9af0,25,47),(0x15365064,25,51),(0x53814fd,25,55),(0x7f61cde0,26,34),(0xfba0b50,26,46),(0x16838321,26,55),(0x1d5044ed,27,34),(0x21113e6,27,46),(0x1194a2d8,28,46),(0x4870aaf,28,53),(0x8063e7,28,55),(0xcd9522,29,29),(0x4abf68a2,29,35),(0x10cebbd,29,40),(0x5fe8a37,29,46),(0x2a7ce224,29,51),(0x1c03be2b,29,53),(0x871dce9,29,55),(0x9d79fe0,29,57),(0x5be521a,31,46),(0x182fb41,32,46),(0x122b55f9,33,34),(0x4c842,33,46),(0x58ec129,34,38),(0x2d924e2,34,40),(0x31d984df,34,44),(0xb31dbd63,34,45),(0x57ef7b77,34,51),(0x3a5c1850,34,56),(0x80844563,34,58),(0x2a1bc6c,35,53),(0xa91657d,36,40),(0x90308da7,36,45),(0x16482049,36,48),(0x140ef89ed,36,51),(0xebb9f3b7,36,52),(0x1c45556,36,56),(0x289a003,37,47),(0xb674c3,38,46),(0x3582120,40,50),(0x171439a,40,53),(0xb1f282,40,54),(0x393528,40,55),(0x272dab78,43,47),(0x12bcb91a,44,46),(0x3816efbe,45,53),(0x1ea38689,46,47),(0x3f26cd5d,46,58),(0x7b7e5508,47,52),(0x2b8cd93a,47,54),(0x30ab4cf3,51,53),(0x14f3866,51,55),(0x17d9cdef,53,57),(0x688e4b87,53,58),(0x2f019c49,54,58),(0xbffa2d6,55,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x1709d3,![22,11,-1,6,40,-16,-16,8,-23,-9,10,3,-4]),(0x4670d7e,![4,0,2,0,-3,-1,-1,-1,1,-3,1,-1,2]),(0x161da3,![10,7,-40,-3,-10,23,23,-10,-22,-3,40,-33,-7]),(0xa8fec8c,![2,-3,-1,-4,1,-1,-1,2,3,1,2,0,-2]),(0x60337,![15,-26,-15,-40,6,-11,-11,22,35,13,23,5,-19])]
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
theorem conclusion : AffineWireTree.Solves t15147 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15147

namespace W113Vega13.C00.N15148
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15148
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15148.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x2764e2d05b6862e55131a0,0x1001010110120,[.raw 2 0x1f775df 27 0xa380a3705320a2f0a220220041d041a061904181915013a020304]⟩,⟨2,0x1f5744103984f3f2394f26,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013a02]⟩,⟨2,0x1763dd26bbe7f2063131b36,0x1001010100120,[.raw 2 0x1f777df 10 0x13202013a0204020306]⟩,⟨2,0xec8d0c508b38b9b99a846e,0x1001010101120,[.raw 2 0x1f7775f 10 0x132020304013a020404]⟩,⟨2,0x1677751dd2263c64775c82e,0x110201000011,[.raw 2 0x35fdff5 22 0x13a02012a01290128012701261421141a461801af11]⟩,⟨2,0x876b78a60498e6bb593ad4,0x110101001021,[.raw 2 0x35ddf7d 27 0x13a0203040a380a3705320a2f0a220220041d041a061904181915]⟩,⟨2,0x32cbea60b77162c278a25c,0x110101010021,[.raw 2 0x35dddfd 10 0x13a0204040132020304]⟩,⟨2,0x5d29d9a8b55aa263001a58,0x110101011021,[.raw 2 0x35ddd7d 10 0x13a0204020306013202]⟩,⟨2,0x60977e9dd7e7b8b651cdde,0x110012000111,[.raw 2 0x35f7fd5 23 0x12d020f3a0a330532052f052e0a23021d08180a030a13]⟩,⟨2,0x166b37e54a5c7fa78eb7052,0x110102000011,[.raw 2 0x35dfff5 30 0x13a0202893301f02f012707261421141f281a1e1960180a150a1102ed17]⟩,⟨2,0x17b9d658828a3452dfbf54,0x1001012111100,[.raw 2 0x1f7755f 30 0x2893301f02f012707261421141f281a1e1960180a150a1102ed17013a02]⟩,⟨2,0x16b643b5d85fdefe3f4412c,0x110011000120,[.raw 2 0x35f5fdf 23 0x12f020f3a05330532052e0a22021d041a04180a030a13]⟩,⟨2,0xf85923cee009125c103816,0x2100100111100,[.raw 2 0x37df55f 6 0x13802012b02]⟩,⟨2,0x79d0bad555f1875188649a,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013802]⟩,⟨2,0x14ed76b656c2341e9271b6,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x6f18168d53c8f6c3e7e828,0x1011010001211,[.raw 2 0x1d77f75 8 0x131020304012c02]⟩,⟨2,0x2f84b7dcf36fc814f523e,0x1011012001011,[.raw 2 0x1d77f75 8 0x12b020304012c02]⟩,⟨2,0xc75c01c363155f71bce1c,0x1001102110000,[.raw 2 0x1f5f5ff 25 0xf3a053905330532052f052e0a23021d08180a13012d020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15148.length) := [(0x7e6d1d835b20d8ee4f6bd4,3,39),(0x31fc7769f16b4925d0f5fe,3,40),(0x40fa793f7303a5a1db26f6,3,41),(0xea4c2e55bc8286a52fa5b4,13,13),(0x298b9f1c2cecc68f78c4ec,13,26),(0xfc10c9f9945dc8edb92ca,13,49),(0x178ce02b08c3bd462aa4a48,14,46),(0x5d8144313085001d409684,14,53),(0x136cd34467bae3719d6c7a8,14,56),(0x6854ac73205d8fca236cac,15,26),(0x4394136bf7d8db6724d578,15,31),(0xc84d18d7e3ed5964454f08,15,49),(0x45f7d8b67bfd096f31786,16,56),(0x1cfd82071e6cb2876878340,17,34),(0x70ad5f6da12548436821b6,17,47),(0x14d83c32b3aa94ea9c0ae9e,17,53),(0xe529039140bf8ed13488b2,17,56),(0x142966ab900c393b883f28,18,53),(0x2ac42fa2731c95aa4af8914,18,56),(0xef147eb0c757de675db1ee,20,47),(0x344a7156f5d2fd58305493a,21,57),(0x8bcf0817858b61579a3c1c,22,22),(0x4d25506857684b4c5f0cde6,22,45),(0xd6e9782a1304ea062c93c0,23,32),(0xe2ac692a01bd522ab0534,23,40),(0x1adef2e3423300c672f9f8c,23,47),(0x33902bb20e4f4d3077f50e8,23,55),(0x7721f9eda781d54d58d7e4,23,57),(0x292710ff50c2f02714e96c,24,24),(0x7cf081ba62d30b51398a96,24,38),(0x1aa996d11ea3f7eaeee790,24,39),(0x5f16823e76452f3e72bf68,24,40),(0xce812b0725e06aab1dabf2,24,44),(0x711db5a0e72abe4d5eaada,24,47),(0x9f83fbfce6720efcc918fc,25,28),(0x26e29345eea502bfe02f59e,25,55),(0x290762ee19ea9694edd5d2e,25,57),(0x47f56fbb3c4a3c67863a7c8,26,34),(0x1b7322c3378da0e7628e7c8,26,35),(0xc229fd59a73a7960aae,26,40),(0x29960bd9bdef98fdcd4df10,26,45),(0x18a9cda666ec822548ef258,26,49),(0xdd2ea5c97eb54e8e998fae,26,56),(0x215b50b74cef2b2d397d378,27,34),(0x1e9af02138db0737d245dcc,27,46),(0x2ba6980f65e3f5da456e6bc,27,58),(0xaf93c0d7c9e73818c044b8,28,46),(0x16dca2817366c297926f40e,28,53),(0xaaad0ffb92057fba0ed3c0,29,29),(0xc912c60e8fddb567474e8,29,40),(0x1801dcf6ce0748fd6e5246e,29,53),(0x19af41363ef1bacfa6d854e,30,55),(0xcdd223846e50c03a069fe,31,40),(0x2b7220b9ccb12aa40f6aef4,33,35),(0x176c0038bbb685048e0de0,33,40),(0x180ef47e3df205b0f612824,33,45),(0x4e8290aa631f9a16555f30e,33,46),(0x205c2126e618ac0c9859042,33,47),(0x22b2f527154842d5b7f0dd8,34,38),(0x3a5b673d3291cd0fb03986,34,39),(0xf249175c24384f16114286,34,42),(0x43d8aa4b9c39dae38e6fa6,38,46),(0xae6a6b0d8989cc68661541,38,47),(0x13054a6789abd7edb670ca3,38,58),(0xbf447536e944c9f61a3b7f,39,51),(0x47f29bd580edf523575629,39,55),(0xb0b0ec8a7e54b9229c56,40,40),(0x4384e7a839462895695f7e,40,49),(0x73399194c926202e10c410,40,51),(0x3620fd994850a2454fbac3,40,54),(0x202d81a051389c898ac874,41,51),(0xb3285e5f383e6a87a3bdb0,42,47),(0x34443563d92dd3a7d7ab16,42,58),(0x2497e898b86f945327f300b,56,56)]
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
theorem conclusion : AffineWireTree.Solves t15148 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15148

namespace W113Vega13.C00.N15151
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15151
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15151.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x3df4c,0x1001010100120,[.raw 2 0x1f777df 16 0x132020139013801370133013102240c]⟩,⟨2,0x220b5,0x1001010200110,[.raw 2 0x1f77fd7 27 0x13202053705360533052d012814240a23142206210420021d2317]⟩,⟨2,0x1a491,0x110101010021,[.raw 2 0x35dddfd 16 0x1390137013102240801380133013206]⟩,⟨2,18690,0x110101011021,[.raw 2 0x35ddd7d 16 0x139013801370133013102240c013202]⟩,⟨2,0x1dab7,0x110102000110,[.raw 2 0x35dffd7 8 0x134020133020704]⟩,⟨2,0x36f71,0x110012000110,[.raw 2 0x35f7fd7 31 0x12f0205360534018c3305311930012a7824161d18180c170a140e1201af19]⟩,⟨2,53291,0x1011010000112,[.raw 2 0x1d77fd7 6 0x13102013702]⟩,⟨2,31538,0x1011012000011,[.raw 2 0x1d77ff5 10 0x12b0201380133012c06]⟩,⟨2,48937,0x100102111100,[.raw 2 0x37df55f 10 0x1380133012c06012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15151.length) := [(4186,0,0),(9531,0,1),(8733,0,2),(8988,0,3),(9524,0,4),(9028,0,5),(10254,0,6),(8802,0,7),(9240,0,8),(9910,0,9),(9664,0,10),(8063,0,11),(9346,0,12),(4688,1,1),(9160,1,2),(9475,1,3),(9443,1,4),(9435,1,5),(8843,1,6),(10225,1,7),(9735,1,8),(9117,1,9),(9299,1,10),(9500,1,11),(9175,1,12),(4488,2,2),(9365,2,3),(8533,2,4),(9922,2,5),(9748,2,6),(9159,2,7),(9082,2,8),(9624,2,9),(9665,2,10),(8796,2,11),(9635,2,12),(0x3fb05d,2,47),(3885,3,3),(10542,3,4),(8441,3,5),(10767,3,6),(7874,3,7),(9435,3,8),(9653,3,9),(9386,3,10),(8017,3,11),(9478,3,12),(0x1cdd5e,3,49),(4349,4,4),(9963,4,5),(8023,4,6),(11788,4,7),(9939,4,8),(8775,4,9),(9290,4,10),(9901,4,11),(8952,4,12),(4381,5,5),(10607,5,6),(7283,5,7),(8796,5,8),(10048,5,9),(9440,5,10),(8675,5,11),(9587,5,12),(3886,6,6),(10849,6,7),(9471,6,8),(8531,6,9),(9318,6,10),(11413,6,11),(9683,6,12),(3956,7,7),(9453,7,8),(10375,7,9),(9216,7,10),(7527,7,11),(8578,7,12),(4725,8,8),(9726,8,9),(9336,8,10),(8999,8,11),(8843,8,12),(4140,9,9),(9068,9,10),(10279,9,11),(9933,9,12),(0x124ec1,9,46),(4625,10,10),(9699,10,11),(9598,10,12),(3579,11,11),(9559,11,12),(0x3ea8ba,11,36),(0x52c2b,11,46),(4664,12,12),(0x32b72,15,47),(0x9ff02,17,34),(63192,17,53),(14067,18,46),(0x1b017,20,53),(19450,21,53),(0x14db41,24,34),(0xdb91f,24,36),(0x9229b,24,43),(0x4133a,24,46),(10492,24,47),(0x20518,24,53),(87612,24,54),(0x19641,25,49),(0x65713,26,46),(0x48db5,26,47),(0x21631,26,49),(0x6153e,27,46),(0x1a14c,29,46),(0x21b2c,29,53),(0x1dd5e,31,47),(0x4f97a,32,47),(0x2394e,34,38),(0x61992,34,47),(0x575110,34,49),(0xa8ace,34,50),(0x6c0798,34,51),(0x35aeb2,34,52),(0xd91f9,35,49),(17592,35,52),(64873,35,56),(0x1ad4e,36,40),(0x134015,36,44),(0x233018,36,47),(0x584726,36,49),(0x502fe,36,51),(0x96edd,36,57),(13922,38,53),(13797,40,43),(4515,40,50),(5203,40,56),(45703,40,57),(0xcf951,43,53),(972,43,57),(0x3e04a,44,46),(23319,44,55),(0x28b0b,45,45),(0x177c82,45,49),(0x8560d,46,48),(0x14700e,46,55),(0x27ba7,46,56),(19185,47,47),(0x155811,47,50),(0x34a70,47,56),(0xeadaf,49,53),(29252,49,55),(0xe2954,49,56),(0xdeac9,49,57),(0x56452,50,53),(14090,50,57),(0x165304,51,53),(90768,51,56),(0x313b5,52,53),(0x515c2,53,54),(0x129747,53,57),(0x542a8,56,57),(82267,57,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(545,![13,4,3,0,40,-12,-10,20,-6,-8,-6,7,-7]),(352,![23,-27,-31,-33,-2,7,-1,11,19,24,38,8,-40]),(492,![20,-8,5,38,-36,33,-38,40,0,-15,-3,40,-3]),(294,![40,5,31,-3,40,-24,-20,-5,7,-8,-12,40,-12]),(343,![13,-8,15,-40,1,9,22,-23,5,-25,-9,-16,18]),(306,![10,-16,2,7,-30,30,-28,36,14,-40,-1,29,31]),(378,![3,19,-13,0,40,-33,-10,24,16,7,-6,-9,-29]),(531,![40,-6,2,-23,4,0,0,-14,13,-14,14,15,-11]),(65559,![1,-3,-4,-1,-1,3,2,3,-2,2,3,-3,-3]),(0x44c19,![1,2,1,-1,-1,4,-4,2,0,0,-3,1,-3])]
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
theorem conclusion : AffineWireTree.Solves t15151 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15151

namespace W113Vega13.C00.N15153
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15153
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15153.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0xa2b169d3a37de0af27608,0x1001010200110,[.raw 2 0x1f77fd7 29 0x13202053a0537053601280a240a230f2206210520011905040a002319]⟩,⟨2,0x439692b8569eeab63d070,0x110101000021,[.raw 2 0x35ddffd 27 0x13a020f380a330f32052f0a2e0a230220041d081a021904181917]⟩,⟨2,0x9f858370eb9440c3bcc80,0x110201000011,[.raw 2 0x35fdff5 22 0x13a02012a01290128012701261421141a461801af11]⟩,⟨2,0x14c6ef99d4e1a5b3797d8,0x1011012000011,[.raw 2 0x1d77ff5 10 0x12b0201380133012c06]⟩,⟨2,0x5b0c4af99607f24e3aaf4,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013a02]⟩,⟨2,0x5620dc39253e6ab93c668,0x110012000111,[.raw 2 0x35f7fd5 23 0x12d020a3a053705360a330a32052f0a2e021d08180f13]⟩,⟨2,0x611c38a75ab4358308924,0x1011010000211,[.raw 2 0x1d77ff5 10 0x1310201380133012c06]⟩,⟨2,0x5a94cbc1e058513075d00,0x110101010021,[.raw 2 0x35dddfd 12 0x13a02040401380133013206]⟩,⟨2,0x1a0e2c880d3d21d925b94,0x110101011021,[.raw 2 0x35ddd7d 12 0x13a01380133020408013202]⟩,⟨2,0x17b02f6ee29e0ac0f530,0x110102000011,[.raw 2 0x35dfff5 30 0x13a0202893301f02f012707261421141f281a1e1960180a150a1102ed17]⟩,⟨2,0x44e0251a5e2b6a2e66450,0x100102111100,[.raw 2 0x37df55f 10 0x1380133012c06012b02]⟩,⟨2,0x24b8c95d7a8653723a668,0x110102000110,[.raw 2 0x35dffd7 8 0x134020133020704]⟩,⟨2,0x5c9745c9358982fec81c,0x110011000120,[.raw 2 0x35f5fdf 23 0x12f020f3a05380a330532052e0a22021d041a04180a13]⟩,⟨2,0x8efc21e425a5f0bb2748,0x1001102111000,[.raw 2 0x1f5f57f 23 0xa3a053705360a330a32052f0a2e021d08180f13012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15153.length) := [(0x8a64e02923d9ec30d3fa,4,40),(0x1e589740d66668fb6e9958,11,26),(0x719e08fe300506376750,13,13),(0x667bd590f3ecb67322cb0,13,53),(0x255d96593b1aa3ceca550,14,26),(0x1b812afa07412a760090b0,14,34),(0x8c999c4b333449221341c,14,53),(0x25c856e5a3bafcfd9c7ec,14,57),(0x17b98f3b0c70cc44a88bc,15,49),(0x40b9634062a6e12406fac,15,57),(0x5560be00abea16e96407c,16,51),(0x67157676693d0f46f51d0,17,35),(0x1f220da9022e8323b833a4,17,46),(0xa6bff8dc15e6cbe5563f8,17,50),(0x960c6a3dc39f7e1772a4,17,53),(0x37b424e20e5c4f7c9bb8,19,51),(0x7a7c6535ff802244c594a,20,47),(0x1306f0a46446e5d4014aa,21,47),(0x196b04c4a158677dae2870,22,35),(0x960c6a3dc39f7e1772a4,22,53),(0x7746c822ec57c8df6b644,22,56),(0x61474d5f2ccbc5d8cf65c,23,46),(0x884903eb731b8cb7fc402,23,47),(0x1e6eb4b29493b4a035020,24,38),(0x4dbe9e0bea07e9f473ac,24,39),(0xd8563a81545f4036efa6,24,40),(0x3b25953740031457ce050,25,29),(0x927b99ac19ae5a1bddab8,25,49),(0x3cc2a608cc31e66b56380,25,51),(0x1aca85285bacea9f01e260,26,35),(0x3474bedbde19d26b6ea4,26,40),(0xb44fc8572bc70df7caaf0,26,46),(0xeaf99f79a4a1e986ab9a,26,47),(0x22a31303269c5450e8538,26,49),(0x13db203a189d6f0e9b0704,26,53),(0x3bde99d553f16e7aad338,27,34),(0xd01dd77d20c801e4afa5c,27,46),(0x246a169c1461fc61f08ec,27,58),(0x395b61b1e5a6d9e6a9de0,29,29),(0xbbdc093999d71fee635a,29,40),(0x2a818f29668fda1b87bf4,29,53),(0x8082a9eb1e9acefb34dfc,29,58),(0x8c00b33afac140c6558,31,46),(0x1153c5ab318b9969160748,31,49),(0x197769c115aa8da8b8520c,32,55),(0x110b7889082b4305ab72e8,32,57),(0x3d7c1734f2cf77690efff8,33,34),(0xc90f814840bfd10fa8218,33,35),(0x34560562a09164bac154,33,40),(0x112e8e1c2f04cfc8012ad8,33,45),(0x21b0cecb081f50666057f8,33,46),(0x1b285b3c97524853a5a6e4,33,47),(0x2f6ce3145bcd4e0bce624,33,53),(0x3fcd12fb8348af90fb744,33,55),(0x72b26df4c34bb3a9bc630,33,58),(0x7343b29b5f09c5642efd0,34,38),(0x2190e1ff4e86c933b3d5c,34,42),(0x16b75b223267e068796d4,35,39),(0x11c2e1e62a4e45096c8d2,36,40),(0xacca9719c65b7ee17940,38,46),(0x53dc10d3581eae7a69f3d,38,47),(0x34f0aa85b75b3d10a59f0,38,58),(0x1f8d669b0349fda71324,39,51),(0x13b4ef05de5637da5cacc,39,53),(0x299a688d43bdbd0d9ebc,40,40),(0x43996adb0ec4219206,40,43),(0x1d4b8ecc271adf7314e9e,40,49),(0x19c50209ce7c6dafcaf38,40,51),(0x44400f881739884e2fe2,40,54),(0x98c823d9319bb5fc7bd3,41,47),(0xd70d95c278baa6f55e58,41,51),(0xef9bd6d13942828869e,42,46),(0x15254504937c32f41dd2a,42,47),(0x14464ecfe3ca35fb220bc,42,58),(0x18a66d3a61b8d5ebfedb7e,45,45),(0x1311bcbbe10492630ad624,45,57),(0x7d9445442efad801d2d2c,49,57),(0x3d8b3bebaf4c793b22876,56,56)]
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
theorem conclusion : AffineWireTree.Solves t15153 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15153

namespace W113Vega13.C00.N15154
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15154
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15154.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x112cdbc57fa19b8a3a,0x1001010200110,[.raw 2 0x1f77fd7 25 0x13202053705360128142414230a2206210420021d0a002315]⟩,⟨2,0x7d25db8cf0169b07a,0x110102000110,[.raw 2 0x35dffd7 8 0x134020133020704]⟩,⟨2,0xca4fb9e46a8fc4b80,0x110101000210,[.raw 2 0x35ddff7 8 0x13402013a020004]⟩,⟨2,0x2aeed6454bc7682fa,0x110101000211,[.raw 2 0x35ddff5 8 0x134020004013a02]⟩,⟨2,0x3411e541322cb781c,0x1001010111200,[.raw 2 0x1f7757f 8 0x13a020134020004]⟩,⟨2,0x75d3cfa731b00ef76,0x1011010000211,[.raw 2 0x1d77ff5 10 0x1310201380133012c06]⟩,⟨2,0x170fd28ca8c88926c,0x1011010000112,[.raw 2 0x1d77fd7 6 0x13102013702]⟩,⟨2,0x1e159b50cdd2d27d6,0x100102111100,[.raw 2 0x37df55f 10 0x1380133012c06012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15154.length) := [(0xc479c06329879519c,3,26),(0x78544f41570264544,9,25),(0x12c3c15b54be905168,11,26),(0x2311aa79078dfadefc,11,57),(0x1647d27485aec61b36,13,49),(0x3e0093cb350e0af24,13,53),(0x1c50d95db37dc3cba,13,56),(0x3dc15e17aa07fdd72c,14,34),(0x459cf48b1e9d58cf64,14,36),(0x1b3b21d9253c42c41e,17,46),(0x172fa2eaff8bbd38a,18,47),(0xc58eb2331876b3452,19,47),(0x17cfa1174cb1ad40,24,24),(0xbe4e1d0aaeb25ee4,24,29),(0xb5f99ea72bd3294f6,24,46),(0x1211fa4ff4c6a4af0,24,50),(0x5fae94dfdf3bd1fcc,25,47),(0x65c49af04fee56c4a,25,50),(0x164ddd433378d9e6a,25,52),(0xa85adbf1d74de22c,25,54),(0x245fd5d784a4446290,25,58),(0x2f9d9ff22d2d7aea90,26,34),(0x2693a54eb16a6a08d2,26,46),(0x846d989183d22969a,26,49),(0x10ebc909d07d6d4a9e,26,51),(0x22f79ed94e2c4a4a7c,26,53),(0x25fb9fb736755de34,26,58),(0x9d9062dc43713cf60,27,34),(0x1dafbbe8ea86d29c58,28,34),(0xe2b0b5e94e59c7030,28,36),(0x12f014ee39ba9287e,29,40),(0x147daa63117da6d0a,29,49),(0x4f90b9dfc71e5b7e8,29,51),(0x1a66c41f5024732cbe,29,53),(0x9e74450576c601b68,29,57),(0x135b61878f57e1b5b6,29,58),(0x15ca3f0042e9e1cfa8,31,46),(0x13f3875f8289db85b8,32,34),(0x32a9a2700568e4eba0,32,36),(0xe8401e2c72d96bcc8,32,47),(0x21dcc66e9aa203708,32,57),(0x38fd9191381bbc959c,33,34),(0x111567af3dfc411f0,33,46),(0x2dab8d9b409ae548d6,33,47),(0x15c7f06fbc0f8ae702,33,49),(0x193d2be570f1f24152,34,44),(0x21555cc68fbd86360c,34,57),(0x113d7c5521aa512c550,34,58),(0x45329bb3f27b2a64,36,38),(0x586736e170419f40a,36,58),(0x325345270d3e2058f,39,47),(0x21a76a442502a6bff,39,53),(0x416fbbd36cb91637,40,40),(0x26dceaf4ca339aa7a,40,52),(0x9dc5d80f553ab155,40,54),(0x7bbd8cea31902e14,40,56),(0x1059a5df1b0b76aa1,40,57),(0x197c128253028211,42,47),(0xbccacf0109d64947a,43,54),(0x309e6f0f6a41248f44,44,46),(0x1ecc7eb571dcfb7184,44,57),(0x4c09df603dfa60a9,45,45),(0x19bcdb1819ea77812a,45,47),(0x153aee68af0a2a0782,46,47),(0x273789f128bcd722a6,46,51),(0xe66bd8a2e4de027ec,46,53),(0x951c7e646c9fc541d,46,58),(0x9b06a3b88b1088290,47,51),(0x9bd5245fdabee3fc4,47,53),(0x6bcb6eaa993aab75b,47,55),(0x93aa988e19be5c50c,49,53),(0xaafba532c5bcfe0f0,49,55),(0x223de61e855464295c,49,56),(0x1c740935c13080483a,49,57),(0x22312128a2757ae6e9,50,50),(0xc39f7ffbacadfc1f5,50,53),(0xd719015ed37a749e8,51,56),(0x734d9ddc8c6a3bba,52,57),(0x1009ede74b9fd04fba,53,53),(0x7ec36fb4e457f3e38,53,54),(0x44d4a211d4bde6889,53,56),(0x1328359bb863e13287,56,57),(0x887448ef92f1a5d651,56,58),(0x2a77f8ff14adf3d0c0,57,57)]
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
theorem conclusion : AffineWireTree.Solves t15154 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15154

namespace W113Vega13.C00.N15156
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15156
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15156.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 7 → CachedRows.Data := ![⟨2,0x74923,0x1001010200110,[.raw 2 0x1f77fd7 32 0x1320205390a38193719360a2d04283c241e2346221a211020041d021901871b]⟩,⟨2,0x4c53b,0x110102000110,[.raw 2 0x35dffd7 8 0x134020133020704]⟩,⟨2,32247,0x110102001110,[.raw 2 0x35dff57 10 0x1340203040138020704]⟩,⟨2,0x1f00a,0x1011010000112,[.raw 2 0x1d77fd7 6 0x13102013702]⟩,⟨2,20402,0x110101211001,[.raw 2 0x35ddd7d 32 0x5390a38193719360a2d04283c241e2346221a211020041d021901871b013202]⟩,⟨2,28325,0x110012000110,[.raw 2 0x35f7fd7 23 0x12f0205380a3305300a24021d02180217021402121413]⟩,⟨2,1930,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15156.length) := [(11072,0,0),(21148,0,1),(21798,0,2),(21655,0,3),(22301,0,4),(22020,0,5),(21833,0,6),(22040,0,7),(20649,0,8),(21410,0,9),(21962,0,10),(21515,0,11),(21640,0,12),(0x1b6df5,0,46),(11363,1,1),(21654,1,2),(21647,1,3),(20407,1,4),(21251,1,5),(21686,1,6),(20958,1,7),(22937,1,8),(21550,1,9),(20744,1,10),(21693,1,11),(22126,1,12),(0x15e1f7,1,47),(11188,2,2),(21662,2,3),(21935,2,4),(21426,2,5),(21416,2,6),(21096,2,7),(21884,2,8),(20940,2,9),(21672,2,10),(21717,2,11),(21974,2,12),(10847,3,3),(21711,3,4),(21713,3,5),(21660,3,6),(21696,3,7),(21692,3,8),(21686,3,9),(21667,3,10),(21668,3,11),(0x178a0e,3,12),(0x2de94f,3,24),(0x609f8,3,26),(0x45265,3,46),(0x2a478f,3,49),(0x231d45,3,53),(0x1102b6,3,57),(11720,4,4),(21925,4,5),(21336,4,6),(22279,4,7),(20596,4,8),(21869,4,9),(23157,4,10),(21938,4,11),(20921,4,12),(11139,5,5),(22079,5,6),(22344,5,7),(20578,5,8),(21668,5,9),(21630,5,10),(21327,5,11),(21630,5,12),(11137,6,6),(22010,6,7),(21016,6,8),(21373,6,9),(21067,6,10),(21260,6,11),(22000,6,12),(11368,7,7),(20426,7,8),(22290,7,9),(22168,7,10),(21527,7,11),(21160,7,12),(0x7ab2c,7,49),(61108,7,50),(0x19d32f,7,51),(0xe6ae4,7,56),(12050,8,8),(21973,8,9),(21305,8,10),(22202,8,11),(21868,8,12),(11595,9,9),(22494,9,10),(22095,9,11),(20700,9,12),(0x732e0,9,34),(0x468d86,9,36),(11680,10,10),(22247,10,11),(20602,10,12),(11030,11,11),(21287,11,12),(0x46ebe8,11,36),(11293,12,12),(0x227f53,12,47),(0x35c88,13,49),(0x7c32a,13,53),(0xb4208,15,47),(0x2e380,16,47),(0x3d568,17,36),(0x29cdd,19,47),(36500,24,24),(0x2685a,24,25),(0x73658,24,29),(0x31a89c,24,34),(0x2506e4,24,36),(65717,24,43),(0x1361d5,24,46),(0x21c80,24,47),(0xc8f4c,24,50),(0x402a8,24,53),(0xeec74,24,57),(0x86d2a,25,49),(9212,26,34),(0x33e75,26,47),(43999,26,57),(0x187fdd,28,34),(0xe480b,28,46),(0x3e035,29,35),(0x24055,29,51),(0x32f22,29,53),(90569,29,56),(0x2da80,29,57),(0x5964a,33,47),(0x88f5b,33,57),(0x17f6f6,34,45),(0x21e1ca,34,49),(0x5168fd,34,51),(0x1d6fe1,34,53),(0x30ca4,34,56),(0x57c134,34,57),(0x12c68e,35,53),(37843,36,38),(0x181caf,36,47),(0x1f7183,36,51),(0x1bbbe8,36,56),(0x318c19,36,57),(30469,40,46),(2252,40,52),(22984,40,53),(88016,40,55),(0xbccba,45,46),(0x10f98f,46,49),(0x165007,46,51),(0x3ce7f,46,53),(0x3696d,46,57),(0x56340,47,49),(9479,47,57),(0xda7fc,49,53),(0x51688,49,55),(0x94265,49,57),(0x6e802,51,53),(0x2023cf,52,57),(0x8cb59,53,53),(91792,53,54),(0x3d757,54,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(18996,![2,-4,1,0,-4,1,1,1,3,-2,2,-2,-1]),(96,![15,-31,3,0,40,8,-3,17,-29,4,32,4,-18]),(130,![12,-6,-8,0,-10,23,30,16,-40,-23,-30,-23,19]),(2512,![23,-40,9,0,-5,-1,-1,15,35,-17,28,-2,-25]),(2285,![3,4,29,0,2,-13,-5,-29,12,-40,-11,-2,22]),(638,![21,-11,12,0,16,16,-4,10,-40,-13,7,-8,6])]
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
theorem conclusion : AffineWireTree.Solves t15156 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15156

namespace W113Vega13.C00.N15158
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15158
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15158.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 22 → CachedRows.Data := ![⟨2,0x63549afdc3aff6bf4671,0x1001010100120,[.raw 2 0x1f777df 10 0x13202013a0204020306]⟩,⟨2,0x4940b5733ce1a2457a45,0x1001010101120,[.raw 2 0x1f7775f 10 0x132020304013a020404]⟩,⟨2,0xed0c860ae2c4670c05c8,0x110101010021,[.raw 2 0x35dddfd 10 0x13a0204040132020304]⟩,⟨2,0x3d2056400c94460136138,0x110201000011,[.raw 2 0x35fdff5 22 0x13a02012a01290128012701261421141a461801af11]⟩,⟨2,0x6afe538ccf6ac6e3b3dc,0x110101000021,[.raw 2 0x35ddffd 25 0x13a021e3923323c2f3c2e01273c220c1d3a1a0c180a037815]⟩,⟨2,0x1153628cb528e259ef1ce,0x1001010200110,[.raw 2 0x1f77fd7 29 0x13202053a05380a370a36052d022814240a2328220e21082002194119]⟩,⟨2,0x449a3d88ad868a413715,0x1001010110120,[.raw 2 0x1f775df 10 0x132020404013a020304]⟩,⟨2,0x7d1c40e3e1502097fe1d,0x1001010111120,[.raw 2 0x1f7755f 25 0x1e3923323c2f3c2e01273c220c1d3a1a0c180a037815013a02]⟩,⟨2,0x9b91ca52203fd488f1fc,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013a02]⟩,⟨2,0x27573e5f42456249b80c,0x110101001021,[.raw 2 0x35ddf7d 10 0x13a0203040132020404]⟩,⟨2,0xf42348e16ad0a1fe816a,0x110012000111,[.raw 2 0x35f7fd5 28 0x12d02373a5039193469331e32502e01270a192a180a140a1301d217]⟩,⟨2,0x197d6cafb32d15aa98a5a,0x110102000011,[.raw 2 0x35dfff5 30 0x13a0202893301f02f012707261421141f281a1e1960180a150a1102ed17]⟩,⟨2,0x7b55040820146d071e48,0x1112010000111,[.raw 2 0x15f7fd5 8 0x131020b04013902]⟩,⟨2,0x576f5ab8a55a1f2098ee,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x7fcdfbdb3756f0bed77a,0x120011000110,[.raw 2 0x37f5fd7 14 0x12f0201390131012e022202000a]⟩,⟨2,0x172e7dd9a8e8db7e7b402,0x110101211000,[.raw 2 0x35ddd7f 33 0x53a1e390a370a36232f232e01280a2455220421072001190f044b1b0132020004]⟩,⟨2,0x3beb083c3e8ca3837dfc,0x1012010000111,[.raw 2 0x1df7fd5 8 0x131020139020b04]⟩,⟨2,0x1060951ac0a375da6a5c0,0x1021010000111,[.raw 2 0x1f77fd5 31 0x13102053a1e390a370a36232f232e01280a2455220421072001190f044b1b]⟩,⟨2,0x72f2b8997d1e5db7b226,0x1011010001211,[.raw 2 0x1d77f75 8 0x131020304012c02]⟩,⟨2,0x19a912b8a37963a6f58c,0x1001102111000,[.raw 2 0x1f5f57f 28 0x373a5039193469331e32502e01270a192a180a140a1301d217012d02]⟩,⟨2,0xd76b83fb46cee05370b0,0x1102111000,[.raw 2 0x3f5f57f 8 0x13902012d020c04]⟩,⟨2,0xdd04a9e89b9f7f61bfc8,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15158.length) := [(0x14a60a9c96bd5e2510dcc,3,13),(0x8376513b6ebaaa07b480,3,40),(0xa854cb30e0329cf4b7690,11,26),(0x7431364014815e2a717c,13,13),(0x1535d128fd79077dba910,13,29),(0x15b2f0e0bf9db240d9afa,13,51),(0x17fb00e9f44e3c54c2d5a,13,53),(0xe9644b687174c03b2240,15,31),(0x978406d035d643ff6d0,15,45),(0x268cb3c116551a482991e,16,49),(0x97edee567b60a495a042,16,51),(0x24326fcb2f34bc72fb044,17,34),(0x6963aa7ea214ee67147b4,17,46),(0x2700e3b9e7a52a81663e8,17,53),(0x23d0c915458942f1a03e,19,53),(0x2ab4737cc7da2f6dda346,20,47),(0x16847db86871cb9768e3a,22,53),(0x1f1f910fd24fb181e9992,23,46),(0x4460f6c4be494f91bc89c,23,47),(0x17c7f0c9a92acd7789aa0,24,24),(0xabf5b3042f9b4197e2a0,24,38),(0x467ea5d3de4516fbe2c42,24,56),(0x73ed4e9a1798ead9b6e4,25,29),(0x14737bdb7ebabc0eac0fc,25,49),(0xbffd9bfb0c0256a807f78,26,35),(0x865571e063d1cb5b746,26,40),(0x244179a76229e7c005fc2,26,46),(0x8666ce5dddc2638830f2,26,47),(0x16dd87c074c1d27b94622,26,53),(0x186fdcbba7fa5ce00d7a0,27,34),(0x358b83b3cd7cc8dae04b2,27,46),(0x2077b5d54fdefc3780fcc,27,47),(0x1f66bcadb78f97f311766,27,58),(0x7ab32c89d24ba65bc25d4,28,34),(0x4d0cdd71655a03f3a9ce,28,47),(0x23407d18b19be9951ed0,29,29),(0x329233cc3ab263866eb7c,29,53),(0x7abb59b0da01d0944502,29,55),(0x2498d2c387cd2b79bd5f4,29,58),(0x1f24bca5eab987aacde5c,31,34),(0x972423c0448fc1b7736,31,40),(0x2f68011355177d84a520c,31,49),(0x5e130c65db3b42520981a,32,55),(0x9d47e2b945757d51f1b70,33,34),(0x6421adca23ba810562734,33,35),(0x1fe8940e6be341749d98,33,40),(0x2cd096d7f6dd25b1316de,33,45),(0x8340fcdfaa71964fc50ba,33,46),(0x7dd551c061d87ba7dc5e2,33,47),(0xaf89448d0dc9d46080a4,33,55),(0x2ce9125dcfd02aee5af98,33,58),(0x2445685c97901fd40ea2a,34,38),(0xdbcf39c757799a3564da,34,39),(0x23288a21b3d3777a1c96,36,40),(0x9227ebaf1fca9f5eafd1,38,46),(0x15fc51213bac7b977f551,38,47),(0xc433815ee8f7698d8d18,38,58),(0xa72d9c01d827efaac00,39,53),(0xe274bd1719c8e9cdbc5,39,56),(0x8ab5efc5866fada1f7b,40,40),(0xc404b26592acc5472d0,40,43),(0x9b3f8625a97bc886440c,40,49),(0x98889a39b7e90f67c41,40,54),(0x786a85115c2ebcbaf048,40,57),(0x1caec2e7a296bef03b8e,40,58),(0x581c77adde34f70b7e63,41,56),(0x1fddea830472fb9948a9,42,46),(0x98c83d0521bcb2a85fe6,42,47),(0x443b276998cdd74e91d6,42,56),(0x78179863dc570ee4f0b29,57,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 4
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
theorem conclusion : AffineWireTree.Solves t15158 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15158

namespace W113Vega13.C00.N15159
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15159
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15159.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x36ecd,0x1001010200110,[.raw 2 0x1f77fd7 37 0x132027d3801fa3701fa367d2d01292c2805bc2403c22305ee2202ac21019620281d0bc319]⟩,⟨2,0x53384,0x110101000210,[.raw 2 0x35ddff7 8 0x13402013a020004]⟩,⟨2,96624,0x110101000211,[.raw 2 0x35ddff5 8 0x134020004013a02]⟩,⟨2,0x1e8c4,0x1001010111201,[.raw 2 0x1f7757d 8 0x13a020004013402]⟩,⟨2,0x23145,0x1112010000111,[.raw 2 0x15f7fd5 8 0x131020b04013902]⟩,⟨2,24707,0x110101211001,[.raw 2 0x35ddd7d 37 0x7d3801fa3701fa367d2d01292c2805bc2403c22305ee2202ac21019620281d0bc319013202]⟩,⟨2,35990,0x1012010000111,[.raw 2 0x1df7fd5 8 0x131020139020b04]⟩,⟨2,4668,0x1001102111000,[.raw 2 0x1f5f57f 27 0x14390538053505340f3305320f2e0a240418041402132817012d02]⟩,⟨2,3362,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15159.length) := [(9733,0,0),(21884,0,1),(21460,0,2),(21907,0,3),(22136,0,4),(20583,0,5),(20512,0,6),(21437,0,7),(20230,0,8),(21657,0,9),(20173,0,10),(20886,0,11),(21483,0,12),(0x3db479,0,49),(10424,1,1),(21498,1,2),(21047,1,3),(20474,1,4),(21637,1,5),(21654,1,6),(20487,1,7),(20996,1,8),(19519,1,9),(20569,1,10),(20844,1,11),(22213,1,12),(10328,2,2),(21089,2,3),(22006,2,4),(21228,2,5),(21236,2,6),(19997,2,7),(20033,2,8),(21113,2,9),(21345,2,10),(21232,2,11),(21071,2,12),(0x3769e4,2,46),(10327,3,3),(20929,3,4),(21227,3,5),(21253,3,6),(20440,3,7),(20939,3,8),(20622,3,9),(21380,3,10),(21145,3,11),(20856,3,12),(0x19bb9,3,13),(0x213a3,3,25),(0x116b5b,3,26),(0x1459e2,3,53),(0x1a0a28,3,56),(10290,4,4),(21142,4,5),(21103,4,6),(21177,4,7),(21422,4,8),(19851,4,9),(20561,4,10),(21294,4,11),(21555,4,12),(10563,5,5),(21141,5,6),(20738,5,7),(20563,5,8),(20865,5,9),(20720,5,10),(20699,5,11),(21416,5,12),(10569,6,6),(20722,6,7),(20585,6,8),(20840,6,9),(20717,6,10),(20710,6,11),(21424,6,12),(10699,7,7),(21688,7,8),(22572,7,9),(22424,7,10),(21593,7,11),(19362,7,12),(10692,8,8),(22843,8,9),(21849,8,10),(21213,8,11),(19764,8,12),(10553,9,9),(21306,9,10),(21410,9,11),(20556,9,12),(10298,10,10),(20991,10,11),(21246,10,12),(10692,11,11),(20777,11,12),(0x85ee7c,11,34),(0x5dd8af,11,36),(0x11dba3,11,53),(10564,12,12),(16567,13,47),(25479,13,49),(0x11a27f,14,34),(0xafaef,14,47),(0xb7dc3,15,49),(0x29920,16,47),(52811,16,49),(0x1be80,17,46),(0x557a4,19,47),(17771,19,49),(0x2a693,20,47),(38987,24,54),(48381,25,50),(0x43e7d,25,58),(57196,26,34),(0x699e7,26,49),(0xa8fec,28,34),(43831,28,49),(55648,29,34),(18039,29,35),(18142,29,40),(0x1f740,29,46),(0x7168b,29,49),(0xbc3f5,29,51),(0x98a4e,29,53),(0x41fee,29,56),(0x263f1,29,58),(16022,31,40),(44581,31,49),(0x197e79,33,34),(0x336dd,33,46),(0xd6edf,33,47),(0x2aa5f,33,49),(0x1b915,33,53),(0x7d3d4,34,49),(0x1b8b87,34,51),(0x8347f,34,56),(0x6eb3e4,34,58),(0xcd4f2,35,53),(39258,36,38),(98492,36,40),(0x1d4006,36,51),(0x2b2233,36,52),(0x19db69,36,56),(7511,39,47),(3298,40,40),(49704,40,52),(5818,40,54),(0xac911,43,50),(0x40948,43,58),(0x20ff8,45,46),(0x254d9,46,47),(0xfe70f,46,48),(0x754fb,46,51),(0x7a4f5,46,53),(0x68ac9,46,54),(72347,46,57),(0x1fad3f,46,58),(0xd19d6,47,52),(0xe39ce,47,54),(0xd652d,49,53),(94603,49,55),(0xae04e,50,50),(25534,50,53),(0x1a04ed,51,53),(0x11231b,52,53),(0x2fbec,53,53),(0xf513c,53,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(372,![33,-32,21,-8,-37,8,8,16,32,-40,-10,3,18]),(299,![7,30,20,6,8,13,13,-40,-36,-38,-19,-12,31]),(956,![28,-12,29,6,40,-19,-19,9,-13,-2,-10,36,-7]),(1030,![40,-1,-17,-23,-1,9,9,-33,-4,-1,32,7,-25])]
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
theorem conclusion : AffineWireTree.Solves t15159 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15159

namespace W113Vega13.C00.N15163
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15163
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15163.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x3ad7cb03515ff01590,0x1010010000211,[.raw 2 0x1df7ff5 12 0x1380201370133012c020908]⟩,⟨2,0x24870830cc3bd4724,0x1000100110200,[.raw 2 0x1fdf5ff 12 0x1360201370133012d020908]⟩,⟨2,0x33a5be86c058147e18,0x110102000110,[.raw 2 0x35dffd7 8 0x134020133020704]⟩,⟨2,0xe8cc2a455a16ef32c,0x1010010001211,[.raw 2 0x1df7f75 12 0x1380137013306012c020904]⟩,⟨2,0x3b7da004f46647df0c,0x110012000110,[.raw 2 0x35f7fd7 19 0x12f0205360a330530021d041702140212140f]⟩,⟨2,0x1a3c017f7a499e99c8,0x2000100111100,[.raw 2 0x3fdf55f 12 0x1370136013306012b020b04]⟩,⟨2,0x27af9e7fb898ac6c,0x2100100111100,[.raw 2 0x37df55f 12 0x13701360133020b08012b02]⟩,⟨2,0x66bdd476bfe5aba58,0x111011001211,[.raw 2 0x3575f75 12 0x1370133012d020908013602]⟩,⟨2,0xd45ae3d61f2835bc,0x110110002110,[.raw 2 0x35d7fd7 6 0x13702013302]⟩,⟨2,0x39a9ed61e3d94ae184,0x2001010100110,[.raw 2 0x3f777d7 8 0x13202012e020004]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15163.length) := [(0x7ff5ffdf9946369e46,0,46),(0x829146c8ab49ba8d68,3,25),(0xcc8b768f8d9c535b28,11,19),(0x10ae2b08c1afe20b6d0,11,46),(0x1e0e195ac5fb50375e4,11,50),(0x361f22883a2d12a8d30,11,52),(0x350182e63f3ae440d0,13,29),(0x113d23eac1b556567f0,13,51),(0x70dde3a88dec96a960,13,55),(0xa108ed77c8f73abef0,14,34),(0xa68a7f9be4d3f0a6b8,14,55),(0x177742ec09778a350c,18,46),(0xdaca7381d9884d34cc,18,51),(0x78e4e516891a5506d4,18,56),(0xe4b3877d2a77622d4,19,51),(0x1821ee517ffab77444,19,56),(0x15cd4acd2d6f8a2928,21,29),(0x180392c0270f5c83a8,23,29),(0x69a7dab24a0105584,23,40),(0x2407bded83475ad7b8,23,53),(0x61cfbf183056404a90,23,55),(0x50725a2133adc37188,24,25),(0x1968f4c9ba4990c5a38,24,34),(0x4730bcf7ca6736ae08,24,36),(0x2a72ec6238d2afe500,24,43),(0x3f4234901312dae808,24,46),(0x59fc5f6405919a8f84,24,50),(0x2a75c90b92049648d4,24,52),(0x212f59bd4ac11f8128,25,29),(0x8edf5ca6dcf478745c,25,45),(0x803dbdda1d53f293f8,25,47),(0x7cf32ba3f6c0a22ac8,25,51),(0x576da16b671f8b4040,25,56),(0x1fb0389240e694e050,26,29),(0x1770cfb364e4dd3b3a8,26,34),(0x8d3a2e5f790858eaf4,26,46),(0x9406622203fb2b8ef0,26,47),(0x3e79c89be4326bf764,26,55),(0x146c6550b2a3842c2c,26,56),(0x1cac1e34d9fa2914c8,27,34),(0x13e414cdbac421acb0,27,46),(0x695bc48692b26c24d8,27,47),(0xa64d9b862209b4348,28,29),(0xa9cd7d404227090ad0,28,34),(0x2e77dbf30affd6ec58,28,36),(0x205c2fa3bf17dd3bc,28,40),(0x7ef0bcf1b23de0e242,28,47),(0x525c28e7e260f9b530,28,52),(0x4680e29d7d6c7abe7c,28,53),(0x30fa15ef13a78e180,29,33),(0x1bfa624efbc698b30,29,39),(0x33470f641df8c8e4c,29,40),(0x12734c9339037ff0,29,41),(0x7b8ea9e2235ffd00c,30,51),(0x10c19afb3008bc520,30,53),(0x1e57c463538d5fffd6,31,47),(0x3cf856a5ae729810a0,31,56),(0x53e4cc213c5081ae68,33,34),(0xa304c1e74b2bc13b90,33,55),(0x2629bddb072c071c5c,34,40),(0x2c8523b1d8f353877c,34,44),(0x371fe20b686c11e2c8c,34,45),(0xa64ca539e455180784,35,45),(0xd0f6415f4d9873dab8,36,49),(0x170a22f70feb2ec7e2,38,47),(0x1970dfa62da2b92ea6,38,55),(0x1811fbc704f061ca1,39,47),(0x132262190564f6432e,39,51),(0x2d765011a4c7dc02,39,53),(0xa1d15546e623e60,40,40),(0x7bb935bf2170df60e,40,51),(0x140eb8be25f3aa758ac,44,46),(0x772f5610c82cb3b684,44,50),(0xbd46f1b0e2b0bd00a8,44,52),(0x8e0f37760af31bee75,45,46),(0x3de300a55ed057a332,45,50),(0x25fc8631ed035eee1e6,45,56),(0x41e87c203386804546,51,55),(0x2b440e44b60284100a,52,53),(0x19b6223a311298f566,53,53),(0x280156dad027b21446,54,54),(0x531cad53b1221277aa,56,56)]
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
theorem conclusion : AffineWireTree.Solves t15163 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15163

namespace W113Vega13.C00.N15165
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15165
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15165.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x16b81bba8d7b0018d0,0x1010012000111,[.raw 2 0x1df7fd5 31 0x193928360f33142f052e142d232b0221081f021902170415020e461b013802]⟩,⟨2,0x202f745b8c979f5068,0x1020010001111,[.raw 2 0x1ff7f55 29 0x1390219381936193519344b32192f0428012632230a20281d0a1c7d19]⟩,⟨2,0x43f2d715b3f074f550,0x2010010001111,[.raw 2 0x3df7f55 29 0x139027d3801fa3601e13201af2f322e07280327461d78121e0d03a915]⟩,⟨2,0x46ca67724e25345d88,0x1010010001121,[.raw 2 0x1df7f5d 27 0x1390214380537053605340532052f0a22041d041902130a011917]⟩,⟨2,0x7bf3012e4f706f3458,0x110012000111,[.raw 2 0x35f7fd5 14 0x12d020138013701360133012b0a]⟩,⟨2,0x4b03a004f7d2dbbb5a,0x110102000110,[.raw 2 0x35dffd7 8 0x134020133020704]⟩,⟨2,0x15906053480c77b606,0x1000100111200,[.raw 2 0x1fdf57f 14 0x137013601330601380131012d06]⟩,⟨2,0x5ab88552fbaca7199c,0x1010010200110,[.raw 2 0x1df7fd7 27 0x139013601350232022f012e022b02240223042204150138020004]⟩,⟨2,0x26a687e8ec750be3ee,0x110011000210,[.raw 2 0x35f5ff7 16 0x12f020138013701360133013102000c]⟩,⟨2,0x6066db2d78646b6ef6,0x2000100111100,[.raw 2 0x3fdf55f 12 0x1370136013306012b020b04]⟩,⟨2,0x36ec54e2b8c13466e,0x111011000211,[.raw 2 0x3575ff5 14 0x1380131012d0601370136013306]⟩,⟨2,0x9c32b86a1104b4e4a,0x110110001120,[.raw 2 0x35d7f5f 25 0x137020539053605340f3305320a23041d041902130a011915]⟩,⟨2,0x7ec53951adcec4e82,0x1001102111001,[.raw 2 0x1f5f57d 19 0x5360a330530021d041702140212140f012f02]⟩,⟨2,0x7addebc85232cc24fa,0x2001010100110,[.raw 2 0x3f777d7 8 0x13202012e020004]⟩,⟨2,0x176fd05d13005a453e,0x2110101011001,[.raw 2 0x35ddd7d 8 0x12e020004013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15165.length) := [(0x12dbf001964890c248,0,40),(0x11b1a1da26ae14ea4e8,11,17),(0x177df187a1959c8e440,11,19),(0x21a65d00131800178e,13,47),(0x17bf43cf30e69b47ce2,13,51),(0x2353b6b1d48f1c45c4,13,57),(0x108f8775bbfaa6a930e,14,55),(0x1fa549f1fc555a989c,15,34),(0x3b390757564eb024f4,15,47),(0x2fa961b6dc82eeeefe,16,54),(0x3fb53bfe5b8fdc8de4,16,57),(0x620b9203ca4dd967d0,18,18),(0x9c51a6c5955b44ac50,18,54),(0x12a147780b17e0a67ea,19,54),(0x125892efc39f1a3d26,21,47),(0xfd2a4f8fe2aad4c4e,21,55),(0x1395922ae8b53694176,22,47),(0x2254d1e1825b1fd8b4,22,57),(0x44fddd5934b3e95050,23,29),(0x617f5fb1b7b5521f6,23,40),(0xae0e68975af6a6e614,24,25),(0x125051b4347300547bc,24,34),(0x20fe2eda22e0fafd2e8,24,36),(0xa1eb6094ed56eda460,24,43),(0xa9b9411d0dabd61de6,24,55),(0x2671054129f0333d4c,25,26),(0x4c69486f6b68f5bd10,25,29),(0x9c9042a3386bec3be,25,40),(0x16b819a74264867ed80,25,45),(0x4b56b5f36c08db2328,26,29),(0x3f57e19cdeeeab84560,26,34),(0x8b7e85f9ddac8bc9be,26,43),(0x19b492d2b0d6e4d6962,26,46),(0x69ee62b500346b53b0,26,47),(0x10a1f312ef1dcb973b6,26,50),(0x48f858880dacdb58f4,26,54),(0x257e176d435cb9f18c,26,55),(0x10af30ad23cd999dd0a,26,57),(0x2fe2657cc2fe6fb4a80,27,34),(0x49f657a58212df4694,27,53),(0xe193d612979cb42ac,28,29),(0x1bf3a4b2d9268a98e,28,40),(0x1b7b06cb899f9d7740,29,29),(0xd05adc1dc85d8ad40,29,30),(0x1f587bba2443a1871c,29,33),(0x43f23514ccc058920,29,39),(0x513b9b2c1334419c4,29,40),(0x120a2f7f231ce05328,29,41),(0x732fbc01890d390480,29,56),(0x15ed3b5f12542740c6,30,47),(0x875fdf0dba86b44f5a,30,54),(0x1408e1090e7f1b6d2e,31,40),(0x357e1b8496b8a1f3ae,31,53),(0x9ccaf0c17125b7e674,31,57),(0x4b6d1253f2115df4f4,32,50),(0x223690ef40b990c9668,33,47),(0x85820f90b7cf566a6,33,50),(0x624cd30791c5a866a6,33,54),(0x1caa6cc83078ca29ee0,33,55),(0x737ea708b15f1569a6,33,57),(0x6f96562d6314aeaa64,34,40),(0x111e63c5475d6be18a8,34,53),(0x1362ebb68b06833c19,38,47),(0x4312654e22c57a6129,38,55),(0x26f9af4d8e4200361d,39,51),(0x4a3f97e927cb86094,40,50),(0x213dc3877532889856,40,51),(0x1e762876f691c1a23a,40,53),(0xb8506e171950daaaa,40,56),(0x25ebc0cb7a521e53ec,41,45),(0xf21f6bbba1fab7973,41,47),(0x3260f0658ecf11b038,41,57),(0x28eb4508c6a434e08c,42,47),(0xb73ea077f3bf840cb2,46,51),(0x1e7f0b30f0a0c25bda1,49,55),(0x1cd0a222d7797a2e87e,53,53),(0x610b5efadbef2039dd,54,56)]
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
theorem conclusion : AffineWireTree.Solves t15165 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15165

namespace W113Vega13.C00.N15167
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15167
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15167.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,15249,0x2110010000111,[.raw 2 0x35f7fd5 14 0x13a020138013701360133012b0a]⟩,⟨2,74400,0x1210010000111,[.raw 2 0x1df7fd5 6 0x13a02013802]⟩,⟨2,2968,0x1000100110200,[.raw 2 0x1fdf5ff 14 0x136020138013701330131012d0a]⟩,⟨2,0x38421,0x2000100111100,[.raw 2 0x3fdf55f 12 0x1370136013306012b020b04]⟩,⟨2,0x42112,0x110102000110,[.raw 2 0x35dffd7 8 0x134020133020704]⟩,⟨2,67599,0x110012000111,[.raw 2 0x35f7fd5 14 0x12d020138013701360133012b0a]⟩,⟨2,49319,0x110012001111,[.raw 2 0x35f7f55 14 0x1370133012d0601380136012b06]⟩,⟨2,0x1f180,0x1010010201110,[.raw 2 0x1df7f57 16 0x23701360133012b02230a0139020004]⟩,⟨2,23485,0x1010010201111,[.raw 2 0x1df7f55 23 0xa3a0a3705350f33052f1e240a23021908161913013902]⟩,⟨2,44423,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13102013802]⟩,⟨2,20176,0x1012010001111,[.raw 2 0x1df7f55 10 0x1370133013106013902]⟩,⟨2,73978,0x2001010100110,[.raw 2 0x3f777d7 8 0x13202012e020004]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15167.length) := [(34420,0,0),(68239,0,1),(68414,0,2),(68467,0,3),(68267,0,4),(68614,0,5),(68676,0,6),(68660,0,7),(68712,0,8),(68349,0,9),(68670,0,10),(68453,0,11),(68372,0,12),(0x1f8dd,0,40),(76402,0,46),(34413,1,1),(68575,1,2),(68542,1,3),(68846,1,4),(68341,1,5),(68345,1,6),(68361,1,7),(68315,1,8),(68702,1,9),(68329,1,10),(68546,1,11),(68657,1,12),(0x12a0f7,1,58),(34384,2,2),(68549,2,3),(68279,2,4),(68516,2,5),(68546,2,6),(68252,2,7),(68511,2,8),(68662,2,9),(68320,2,10),(68589,2,11),(68624,2,12),(34254,3,3),(68442,3,4),(68521,3,5),(68531,3,6),(68535,3,7),(68490,3,8),(68507,3,9),(68547,3,10),(68534,3,11),(68529,3,12),(27400,3,25),(34579,4,4),(68285,4,5),(68317,4,6),(68649,4,7),(68308,4,8),(68531,4,9),(68607,4,10),(68508,4,11),(68521,4,12),(0x1fd832,4,34),(0x52e6a,4,55),(34345,5,5),(68565,5,6),(68506,5,7),(68568,5,8),(68476,5,9),(68611,5,10),(68622,5,11),(68450,5,12),(34296,6,6),(68564,6,7),(68645,6,8),(68403,6,9),(68545,6,10),(68430,6,11),(68472,6,12),(34475,7,7),(68581,7,8),(68260,7,9),(68682,7,10),(68273,7,11),(68412,7,12),(34310,8,8),(68439,8,9),(68560,8,10),(68459,8,11),(68483,8,12),(34336,9,9),(68405,9,10),(68654,9,11),(68602,9,12),(34292,10,10),(68437,10,11),(68446,10,12),(34340,11,11),(68535,11,12),(0xba18d,11,54),(34302,12,12),(0xae6cf,13,51),(0x1b023,13,55),(0x25a94,14,47),(0x6ec89,14,55),(0xa387e,15,55),(0x9819a,16,51),(1064,18,29),(0x4f9c2,19,47),(0x25995,19,58),(0x894a3,22,47),(0x3bd41,22,53),(0x394a7,22,58),(0x16ce0c,24,34),(0x82873,24,36),(0x3987d,24,52),(86043,24,55),(7071,25,40),(0x3059a,25,51),(0x40dad,25,58),(0x76377,26,34),(0x597a8,26,35),(0xd0c5a,26,43),(0x390bf,26,51),(0x6176e,26,52),(0x8c8e6,26,55),(0x39233,26,58),(0x7e604,29,34),(139,29,39),(1709,29,40),(0x421e5,29,47),(26959,29,50),(41598,29,51),(17775,30,58),(0x36c57,31,53),(39723,31,58),(0xcf7df,32,55),(37291,34,40),(0x2cd14f,34,45),(0x1a12da,34,51),(0x130197,34,53),(0xd9981,36,45),(0x2046f,36,49),(17177,40,43),(7823,42,47),(0xf34c1,43,47),(0x4c9da,43,49),(0x136275,43,53),(0xd6155,45,46),(0x3444b,46,49),(0xc7d09,46,51),(0xe30ea,47,47),(3676,47,48),(0x670bb,47,52),(49762,48,54),(0xfccc5,49,55),(0x4ac05,50,51),(0x7f85b,50,58),(0x74e24,51,53),(46289,51,55),(0x53c3c,51,56),(0x812ee,51,57),(0x1474be,52,53),(33781,52,54),(0x8e6c4,52,57),(0x14f93a,52,58),(29101,53,53),(0xb505b,54,54),(0x7bab3,54,56),(0x8beb5,58,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1522,![3,-5,28,0,-40,10,7,-34,7,14,-14,16,4]),(344,![36,-40,-11,0,-32,16,21,26,21,-25,17,-13,-15]),(523,![3,-7,-17,0,7,34,-18,-10,-18,3,21,40,-21])]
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
theorem conclusion : AffineWireTree.Solves t15167 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15167

namespace W113Vega13.C00.N15168
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15168
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15168.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,37979,0x1000100110200,[.raw 2 0x1fdf5ff 14 0x136020138013701330131012d0a]⟩,⟨2,0x1c083,0x1000100111200,[.raw 2 0x1fdf57f 14 0x137013601330601380131012d06]⟩,⟨2,0x234c1,0x110102000110,[.raw 2 0x35dffd7 8 0x134020133020704]⟩,⟨2,0x25273,0x2000100111100,[.raw 2 0x3fdf55f 12 0x1370136013306012b020b04]⟩,⟨2,37565,0x2100100111100,[.raw 2 0x37df55f 12 0x13701360133020b08012b02]⟩,⟨2,0x32311,0x1001010200110,[.raw 2 0x1f77fd7 14 0x13202013a012e012d022202000a]⟩,⟨2,25442,0x1010010201110,[.raw 2 0x1df7f57 16 0x23701360133012b02230a0139020004]⟩,⟨2,0x26c7d,0x1102111000,[.raw 2 0x3f5f57f 8 0x13a02012d020c04]⟩,⟨2,79046,0x110012000111,[.raw 2 0x35f7fd5 30 0x12d02553a2336053314320530322e232b01270c1a021702141012018219]⟩,⟨2,30189,0x1012010001111,[.raw 2 0x1df7f55 10 0x1370133013106013902]⟩,⟨2,13773,0x1112010000111,[.raw 2 0x15f7fd5 8 0x131020b04013a02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15168.length) := [(10317,0,0),(20600,0,1),(20727,0,2),(20155,0,3),(20544,0,4),(19555,0,5),(20222,0,6),(19866,0,7),(20238,0,8),(19846,0,9),(19466,0,10),(21432,0,11),(21646,0,12),(0x5faad,0,36),(0xfed06,0,43),(0x1c19f1,0,45),(0xabbcb,0,46),(0x2f829,0,55),(9503,1,1),(21033,1,2),(19887,1,3),(19512,1,4),(19977,1,5),(20822,1,6),(19368,1,7),(20843,1,8),(20001,1,9),(20996,1,10),(20030,1,11),(20194,1,12),(10450,2,2),(20056,2,3),(20551,2,4),(19637,2,5),(20071,2,6),(19843,2,7),(20057,2,8),(19850,2,9),(19111,2,10),(21394,2,11),(21619,2,12),(10066,3,3),(20547,3,4),(19897,3,5),(20589,3,6),(20031,3,7),(20573,3,8),(20072,3,9),(20375,3,10),(20404,3,11),(20527,3,12),(0x4f38d,3,57),(9587,4,4),(21187,4,5),(20125,4,6),(20458,4,7),(20096,4,8),(20753,4,9),(21218,4,10),(19498,4,11),(19192,4,12),(9675,5,5),(20874,5,6),(19855,5,7),(20869,5,8),(19940,5,9),(20532,5,10),(20150,5,11),(20533,5,12),(9868,6,6),(20839,6,7),(19753,6,8),(20701,6,9),(20211,6,10),(20017,6,11),(19807,6,12),(9943,7,7),(20860,7,8),(20187,7,9),(21050,7,10),(19805,7,11),(20028,7,12),(9850,8,8),(20710,8,9),(20230,8,10),(20019,8,11),(19834,8,12),(9992,9,9),(20382,9,10),(20054,9,11),(20087,9,12),(0x2f7c46,9,34),(0x358794,9,35),(9927,10,10),(19690,10,11),(19522,10,12),(10823,11,11),(21653,11,12),(0x67267,11,29),(0x25aca0,11,34),(0x115db1,11,35),(0x46ff1c,11,36),(0x200d3a,11,54),(0x24336e,11,55),(10703,12,12),(0x147b9b,12,47),(0x2b0e1,13,34),(67653,13,47),(54151,13,55),(0x19071,16,51),(98377,18,53),(68673,20,47),(11764,24,25),(0x18d39f,24,34),(75323,24,35),(0x18499c,24,36),(0xc0ea8,24,51),(0x9d09b,24,55),(15546,25,26),(1572,25,40),(11355,25,51),(0xa40f7,26,34),(2957,26,36),(0xc92e1,26,43),(0x86ce4,26,46),(0x3e0dc,26,50),(87262,26,55),(0x33e8d,28,55),(91856,29,35),(26935,29,40),(0x4beb8,29,50),(0x3d895,29,51),(0x4be38,29,54),(0x1b95d,29,55),(0x4671e,32,55),(80347,33,55),(0x18912c,34,45),(0x630aa,34,49),(0x3cb218,34,51),(0x18b5f5,34,53),(5064,35,40),(0x4d585,35,46),(13611,36,40),(0x8e9e0,36,45),(0xa509d,36,49),(0x403c53,36,53),(343,38,47),(45737,39,47),(2024,40,40),(4987,40,45),(15340,40,46),(18149,40,47),(25231,40,51),(1740,40,53),(0x36b91,43,54),(0xa1b45,46,47),(0x4e1b4,46,49),(0x14ca10,46,51),(0x1c112,46,53),(0x15e07a,47,49),(0x4d11d,47,54),(0xa396b,49,55),(57387,50,53),(0x49499,50,54),(0x1bdc3,51,56),(0x6bd64,51,58),(0x2c2aa,53,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(966,![16,-40,19,0,-33,9,8,-14,8,3,29,-8,-10]),(752,![28,3,31,1,-14,-8,-7,-13,-7,-9,-22,39,40]),(714,![12,-15,3,0,2,21,22,19,22,-34,-40,6,-27]),(690,![16,24,11,18,-27,40,-30,26,-30,20,-9,-5,-20])]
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
theorem conclusion : AffineWireTree.Solves t15168 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15168

namespace W113Vega13.C00.N15170
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15170
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15170.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x7379352aa04b82b5e5e,0x110102000110,[.raw 2 0x35dffd7 8 0x134020133020704]⟩,⟨2,0x4595f1257aa899f94e4,0x110102001110,[.raw 2 0x35dff57 10 0x1340203040137020704]⟩,⟨2,0x6a2f63e8780c4bf8722,0x1000100111200,[.raw 2 0x1fdf57f 10 0x136020304012d020904]⟩,⟨2,0x427b054f70f158b2260,0x110112000110,[.raw 2 0x35d7fd7 25 0x643401af2f042901276424281f0a1d0a1b321802ac13013302]⟩,⟨2,0x389d5986fe74c9473d6,0x1001100111200,[.raw 2 0x1f5f57f 10 0x1360209020306012d02]⟩,⟨2,0x4fe64440e6a91e45894,0x1001110111200,[.raw 2 0x1f5757f 22 0x12a01290128012701261421141a461801af11013802]⟩,⟨2,0x152b4806f98c4393852,0x110110201110,[.raw 2 0x35d7f57 21 0x52f1422021f021e021d021802100a030f11013702]⟩,⟨2,0x146cf7c998c601f68b08,0x1001010200110,[.raw 2 0x1f77fd7 31 0x13202053805350533052c01281e241e230a220421021f041d021c1403231b]⟩,⟨2,0x957861788013847b3e,0x110101211001,[.raw 2 0x35ddd7d 31 0x53805350533052c01281e241e230a220421021f041d021c1403231b013202]⟩,⟨2,0x2b7f57a253c7c75c35a,0x2001010100110,[.raw 2 0x3f777d7 8 0x13202012e020004]⟩,⟨2,0x317de75be55ecd7a64e,0x2000100111100,[.raw 2 0x3fdf55f 10 0x136020304012b020b04]⟩,⟨2,0x224819cfdc03699128e,0x2100100110100,[.raw 2 0x37df5df 10 0x136020b04012b020304]⟩,⟨2,0x5b7f765e99a36a9e104,0x2111011000011,[.raw 2 0x3575ff5 10 0x12b020b040136020304]⟩,⟨2,0xd036298d065b9d7514,0x2111011001011,[.raw 2 0x3575f75 10 0x12b020b020306013602]⟩,⟨2,0x1387d2aa0709be7a58,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x14510af856852e6f5dc,0x1001102110001,[.raw 2 0x1f5f5fd 23 0xf3705360a24021d021b0217021402121411012f020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15170.length) := [(0xf8bf7918085ad6c7514,3,13),(0x498c55cb7fe4c0967ca8,3,14),(0x35490359ee59d2e5c61c,3,15),(0x11ea44630af4ce61b194,3,24),(0x1fbfd073b1bacbc57fb4,3,26),(0x47dc6e903528c5a2fe4,11,16),(0x70bff92bb8ad0de0010,11,19),(0x8268dc2a8d72625dbac,11,25),(0x9c9fc239e40700d41ec,11,46),(0x555ce840df0d2f63410,13,13),(0xe4ef854ed2290f10c8,13,25),(0x132fcbb58b541d12cb16,13,46),(0x246a77b61cb247720650,13,50),(0x37c483aa4644db79ffa,13,51),(0x4208ef4db7496297c1c,13,56),(0x40259a3d1a4e26395258,14,34),(0x1d11dca05bf9e45d1930,15,34),(0x100015105143c5fef5d0,15,36),(0x5ebd512f2cddcd3b50a,15,46),(0x3678fbfe6f2f08364c0,16,24),(0xb2fb77527300ccd8410,16,47),(0x17fb4dda2f367a42372,16,49),(0x311271b66024864c08a8,16,56),(0x483aedaf3749f434af4,17,34),(0x76b5183bbc52c54e7e2,17,46),(0x457a85338df5f9660a8,18,55),(0x15d2c5a8b8017e6e67c8,18,56),(0xed8f85d2be32b3b5778,20,47),(0x21efd642f10e9cbe8ea,22,43),(0x4e0be27c321873672b6,22,49),(0x8221bf97550233d694,24,29),(0x6e129a47198d18fe92c0,24,34),(0xe75e15fe9dc648622850,24,36),(0x6a8f5ea773e08481ae,24,39),(0x1061abb9253b1bdfc454,25,49),(0xfe07f8205a4c4a5437a,25,50),(0x434b7f9b44ffbc2659d0,26,34),(0x262a7f87ff182971260c,26,36),(0x104885071419e5433256,26,43),(0x24189d7fe8c960af6420,26,46),(0x2a5ff0bb0fe3011367e,28,40),(0x221e49c4e1173c3ba8,29,40),(0x6c97ecff91e314a134,29,47),(0x8b03d2539ef10328030,29,50),(0xdebdf9b1b6fbfd32ff2,29,54),(0x271c72e19b9fb1c60,31,31),(0x40530db899a3e298e8,31,34),(0x373ce05cbbfaa3110,31,40),(0xf56aecd86702d5b69b2,31,47),(0xb706aa123cc70296ff2,31,49),(0x2c59bc2cc80f7840ba8c,31,56),(0x2dac79dd66c81cbbb58,32,36),(0xaf1e2484b1ead0c793c,33,34),(0x39c44665c66e6bce460,34,42),(0xf97d0a1cf1aefb84456,36,40),(0x33ebc725e5094758d72e,36,53),(0x174aa3da2a27af36e5daa,36,56),(0xa432475c0079bc4140,38,46),(0x21edb2c461a9fa057c,40,40),(0x21c8fa08fd08c64f91b,40,43),(0xd1be044ac78ed1f07b,40,47),(0x35287ee5c658ef33f1,40,52),(0x15bd906763fc5bdee82,40,53),(0x13684e4a23f934cc078,40,55),(0x5d72610f39e307e5fc4,40,56),(0x5589bbe2e46e887388,41,56),(0x2312d896e2e362d6c22,42,47),(0x108b73b340ca11a256c8,43,47),(0x79ffd51bf70ade02cb,43,49),(0xb8ec93772c5a20edf2e,43,51),(0xa6a53ea130d07b23ac,44,46),(0x2de84fcd19c860efd29,46,56),(0x23a9f093fa73e71f3dab,47,49),(0x31cb1f4e55d551fe76b7,50,51),(0x5ef11fbe29ab6b8753bb,54,56),(0x4fe0128acb28ea449692,56,56)]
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
theorem conclusion : AffineWireTree.Solves t15170 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15170

namespace W113Vega13.C00.N15173
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15173
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15173.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x12b897c57c1509631808,0x2110010000111,[.raw 2 0x35f7fd5 12 0x13a020b0401380134013306]⟩,⟨2,0x486ca903d65ff43a403a,0x110012000111,[.raw 2 0x35f7fd5 10 0x12d0201380134013306]⟩,⟨2,0xb5e3f4eeaf30ffed227e,0x1020010000111,[.raw 2 0x1ff7fd5 21 0x13a0205380a32052f052e0220021d061c0a030f11]⟩,⟨2,0x7cdcae2afe030423fc70,0x110201000110,[.raw 2 0x35fdfd7 8 0x134020138020004]⟩,⟨2,0x105d9f00503743bbcbb36,0x110201001110,[.raw 2 0x35fdf57 12 0x13402030401390138013706]⟩,⟨2,0x81564cf77a685d097976,0x2010010000111,[.raw 2 0x3df7fd5 25 0x13a020a3805340532052f052e0a23021d061202110a031415]⟩,⟨2,0x299f089aa3e1a7f13dce,0x2010010001111,[.raw 2 0x3df7f55 14 0x13a020304013801370134020b08]⟩,⟨2,0xa0224be52855c79d2f2c,0x1000100110200,[.raw 2 0x1fdf5ff 10 0x13602012d0209020306]⟩,⟨2,0x9c18dc1aef04d0f252d6,0x2000100111100,[.raw 2 0x3fdf55f 10 0x136020304012b020b04]⟩,⟨2,0x17aeb2c82e2c968e210,0x2111011000011,[.raw 2 0x3575ff5 10 0x12b020b040136020304]⟩,⟨2,0x6df22bcf697b12c9a0d4,0x110110200110,[.raw 2 0x35d7fd7 32 0x1963932383236193519327d2f192c0229032702de22281e141d02c519013302]⟩,⟨2,0x69915b3d88bb2b28a78c,0x1001210110001,[.raw 2 0x1f775fd 12 0x13901380137060134020304]⟩,⟨2,0x44dc9be8f4bc3d2fe38,0x1001120111001,[.raw 2 0x1f5f57d 8 0x138020004012f02]⟩,⟨2,0xe04d559c5c026dc0486,0x1001102110001,[.raw 2 0x1f5f5fd 23 0x5390f3705360534021d0417021402121411012f020304]⟩,⟨2,0x938333d88d9dd559ad2,0x1001102111001,[.raw 2 0x1f5f57d 19 0x5360a330530021d041702140212140f012f02]⟩,⟨2,0xac5d2c82ee2a5d33d2c,0x1010010000211,[.raw 2 0x1df7ff5 10 0x13a02012c0209020306]⟩,⟨2,0xed0912424bdc5138d014,0x2001010100110,[.raw 2 0x3f777d7 8 0x13202012e020004]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15173.length) := [(0x859689bb9f65f2f18aca,0,40),(0x9649e6b29d6312767d34,3,38),(0x2953d353346f9d3a7818,3,42),(0x28ac35940132025bb2b2c,11,13),(0x5353657ef7766b989e50,11,16),(0x43ff5fb142003b6ddb6c,11,17),(0x48c9806868ed0d4e2ea0c,11,19),(0x28cc52494754375de61fc,11,26),(0x3127683f1fe19b6b9a62,11,39),(0x1890150530f07f0dcd422,13,58),(0x140eb1f9d71a5d4043456,14,56),(0x7ee6ba7431d616de4470,16,26),(0x7721c5bef97c1db4d060,16,54),(0x5f713563cfa1724b3d5c,16,58),(0x51c05c81eee0a7999690,20,29),(0x1d0b33b12e3b232e059de,20,47),(0x38b4473609aaf624f080,21,29),(0x53f8d455ff3e7748ca52,21,47),(0x2b001a79efedb27fe77d8,22,34),(0x12551167063cb41318242,22,57),(0xee7ef8beaf0990bd3198,22,58),(0x55d89112e62d5a145c4,23,29),(0x898a3c57458714968e20,23,47),(0x1c3bd2480fcd246123d0,24,25),(0x2740c66e3e542a5405494,24,36),(0x16cc9ae6b8a8c74f5d50,24,40),(0xa28678088deae7562b0,24,41),(0x31f67c18910bce31edfa4,24,56),(0x1ef95993bce5ce2ef10,25,28),(0x6ca230a3c68abe117ff4,25,29),(0x4acdb9c84eb6898749a6,25,53),(0x259ac1f29001557134d24,25,55),(0x55c05717dc6889cbe7d0,26,34),(0x18ef2056bd32add44a632,26,46),(0x1074df49d3d61c665aaac,26,50),(0x2f3c97ccd7bf463edec6a,26,58),(0x2c688d4be4d29b5527cd4,27,34),(0x10c8f37f81a2a8c49b4,27,40),(0x5ec01b0cdf4d4c88a83c,28,29),(0x28a5547de43ae79d2a2bc,28,34),(0x50aaaeded459271058f1e,28,56),(0x7f25c079ce463df261c,29,29),(0xc18c27cdab503dd1ad4,29,30),(0xaf225703c43a36ee0280,29,32),(0x10d9cfcf41730ce4f7588,29,33),(0x6559ab33b1a88117d28,29,41),(0x282dd4344c86a37d42fc,30,47),(0xffae68b1f8117dd6614,30,53),(0x24e1bf10347a37ec1b2c,31,40),(0x1bf3fc11d6d580bb49eac,31,53),(0x15e99dbb8372973fc41c4,32,34),(0xd369d102ed865763b924,32,36),(0x5cb6b5dbfdb9677da4254,33,34),(0x16147e60b54888a86ff1c,33,36),(0x2166b54682d097602e7f6,33,46),(0x302377783f8ed5b20e404,33,47),(0x1c63b5848f0bf37847318,33,50),(0x1134e7cb411a1054dd8ac,34,38),(0x3b703f4a0b6d00066d93,38,47),(0x139ff8783b59d48817cd,38,56),(0x224a44b66e3bebce912a,38,58),(0x395c84cef00c6043761e,39,47),(0x1c71214d738c9c9729ce,39,55),(0xba34d94b3ca5a2e1d5,39,58),(0xdc737555fdf7549932,40,40),(0x932341e4fd2b7a53f6f3,40,55),(0x2b79f7a2678d5d1733ec,40,57),(0x2b6142f9db5f91173f46,40,58),(0x69adce372b8b538c1604,41,47),(0x690279756d1fa79d1cd,41,51),(0x2843679391eb9b4a88e9,41,58),(0x428f7dc5c9c76090838,42,47),(0x7ef136118e00eac6dfc8,46,54),(0x3c865637f00e31dc46363,54,54),(0x584e16cd26b6dcc9e0561,55,56)]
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
theorem conclusion : AffineWireTree.Solves t15173 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15173

namespace W113Vega13.C00.N15175
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15175
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15175.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x10ae6bc48dad5e5cee4,0x110102000110,[.raw 2 0x35dffd7 10 0x1340201380133012d06]⟩,⟨2,0x9f80882313472d166,0x110102001110,[.raw 2 0x35dff57 12 0x13402030401380137012d06]⟩,⟨2,0x14fdd8f8ed4ab9f709c,0x110101000210,[.raw 2 0x35ddff7 10 0x13402013b0209020306]⟩,⟨2,0xf6cf0a11c8c71979a,0x110101001210,[.raw 2 0x35ddf77 10 0x134020304013b020904]⟩,⟨2,0x17054d4016dd63ad362,0x110201000110,[.raw 2 0x35fdfd7 10 0x1340201390138013306]⟩,⟨2,0x70109c60176e557132,0x1001210110001,[.raw 2 0x1f775fd 12 0x13901380137060134020304]⟩,⟨2,0x3489ac9db6726737dba,0x1001010200110,[.raw 2 0x1f77fd7 21 0x13202053b052e14241423021f021d061c0a031411]⟩,⟨2,0x16ff5f9e6abc1227e76,0x1000100111200,[.raw 2 0x1fdf57f 10 0x136020304012d020904]⟩,⟨2,0x1aa5ce56869405aa08c,0x2000100111100,[.raw 2 0x3fdf55f 10 0x136020304012b020b04]⟩,⟨2,0x119085ab45832495ac6,0x1010010200111,[.raw 2 0x1df7fd5 10 0x1310224022306013a02]⟩,⟨2,0x4ae760ec61e03abc32,0x101101211000,[.raw 2 0x375dd7f 10 0x13a0201310224022306]⟩,⟨2,0x6e6ea6ecc0797d4c46,0x1001102110000,[.raw 2 0x1f5f5ff 12 0x1380137013406012d020304]⟩,⟨2,0x1244268e5f7284b7ab0,0x1001102111000,[.raw 2 0x1f5f57f 10 0x1380134013306012d02]⟩,⟨2,0x3e88c7e65defc6853e,0x110101211001,[.raw 2 0x35ddd7d 21 0x53b052e14241423021f021d061c0a031411013202]⟩,⟨2,0x35982807326ab2010e,0x110012000111,[.raw 2 0x35f7fd5 10 0x12d0201380134013306]⟩,⟨2,0x138279fa9e4d872dc2,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13102013a02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15175.length) := [(0x1283d5592f7631dc279c,3,13),(0x12f70cc0fd3b752ec18,3,14),(0x90d02dfad26be3484d0,3,16),(0x6a9436f422b1a392af8,3,24),(0x14e06005cf0f66fb438,3,26),(0x25a2f08dd87d817e151c,3,49),(0x5f8dd0e3a1586f9e826,3,59),(0x276d0c33b405ff66e30,11,18),(0x286768cded79ddf4578,11,25),(0x115445b5603d4dc9971c,11,36),(0x15c7201f039923060c4,13,13),(0xa4d7c5f268e3d6be8e,13,46),(0x43c52b72bac9b4dcb38,13,50),(0x194681f15dcb5921d2c,13,59),(0x2473d0712f60aaeacc2,14,46),(0x23bb272698102f1b4e6,16,47),(0x112c90dac621e52f64dc,17,34),(0x18e99c7788c513ee486,17,46),(0x27d147f9d2bfc40335e,18,47),(0x4527e2b30dc0185cc04,20,47),(0x9b51e7c03bac08fa0c,24,34),(0xa9925e35e1ac952c3b4,24,36),(0x3cabace9a5237ea9e5a,25,50),(0x5ea4ac1c6097fb9956,25,51),(0x11047e6a58a42be3ca8,25,59),(0xe872dfce53ca2c06b18,26,34),(0x7fdb244c14eb9b34d84,26,46),(0x45fcab3f607d9f3a796,26,50),(0x39acfdcf192fb953de4,28,36),(0x316454f1aeab0b0b94,28,40),(0x19f9caf6c3474743838,29,34),(0x34ae38f97bbb471bfec,29,43),(0x6046e051db009454652,29,47),(0x1fc4e831d24483c0880,29,49),(0x178536e067e2a47c4c8,29,50),(0x133a2c5d5e5badcb14,29,59),(0xb58bac44fe32d18f04,31,57),(0x3e493d60be03762064a,33,46),(0x62c5443a7550014bf6,34,38),(0x3d2e85e15e9effb9f6f2,34,49),(0xdc7d1b6531366865ca2,34,53),(0xaef34aee728a2ff2ffa,34,55),(0x95a018e02d20a2e8138,35,46),(0x30e1145ed69769b3d24,35,50),(0x88e7a884ebe6be257e,36,38),(0x9093cce0fdb47c6ac88,36,49),(0x50bdcfaa02fe4589d5e,36,51),(0x165a1e448554b2592a22,36,53),(0x682921acab7f4c272a,39,47),(0x9af5145e86b35c1ac,40,40),(0x46561e79ef523bc213,40,53),(0x28757b0a225598f202,40,54),(0x3b2af0e69173e442d7,40,57),(0x6b4ec0e24abc3a2717,40,58),(0x2455884798faa926d8c,43,47),(0xb72f52d2b964d7027bd,43,49),(0x6ceabdc67459cc10213,43,51),(0x24e9fe63bda6d999562,43,53),(0x92191a64344d2c4df2b,43,59),(0x6ab43c013460b62bcfd,45,57),(0x1ed0f72484e4e4f7e1e,46,46),(0x191bf993920060c0e63,46,47),(0x890c88c526c1ebb3120,46,50),(0x62c35f193540af03f4d,46,54),(0x8beb850414e2bbf0a56,46,55),(0x264900104c4e5f98ef3,47,49),(0x547e2f8f574e7760663,47,52),(0x63b7ee4406004003a6d,50,50),(0x4ccb8167c1050e8321d,51,56),(0x17ef996a44f7d8f143a,53,53),(0x187956bb155d79c3ff2,53,56),(0x4793af9610a75c2c661,53,57),(0x367b020c43eb992b45c,54,58),(0x4f5dc8073d597baae27,56,58),(0xe466fcdbeabe20ad69,57,57),(0x102e71f6f129056c80f6,57,59)]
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
theorem conclusion : AffineWireTree.Solves t15175 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15175

namespace W113Vega13.C00.N15176
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15176
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15176.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,46459,0x2000100110100,[.raw 2 0x3fdf5df 10 0x13602012b020b020306]⟩,⟨2,0x320cd,0x2000100111100,[.raw 2 0x3fdf55f 10 0x136020304012b020b04]⟩,⟨2,97307,0x1000100111200,[.raw 2 0x1fdf57f 10 0x136020304012d020904]⟩,⟨2,0x3c534,0x110201000110,[.raw 2 0x35fdfd7 10 0x1340201390138013306]⟩,⟨2,0x238e1,0x110102000110,[.raw 2 0x35dffd7 10 0x1340201380133012d06]⟩,⟨2,9212,0x110102001110,[.raw 2 0x35dff57 19 0x13b01360130012f0203020b01380137012d06]⟩,⟨2,37515,0x1010010200110,[.raw 2 0x1df7fd7 18 0x136012f012b022202030a013a0139013306]⟩,⟨2,5637,0x1010010200111,[.raw 2 0x1df7fd5 10 0x1310224022306013a02]⟩,⟨2,17950,0x1001210111000,[.raw 2 0x1f7757f 13 0x1380201390137013401300209]⟩,⟨2,21619,0x1001102110000,[.raw 2 0x1f5f5ff 33 0x1c83b01963701fa364b2f042801270a1d0a1b28191e18141702ac17012d020304]⟩,⟨2,28498,0x1001102111000,[.raw 2 0x1f5f57f 28 0x6e3b053855365533052f192e01270a2014191418161701be17012d02]⟩,⟨2,306,0x110012000111,[.raw 2 0x35f7fd5 28 0x12d026e3b053855365533052f192e01270a2014191418161701be17]⟩,⟨2,15278,0x110012001111,[.raw 2 0x35f7f55 33 0x12d02030401c83b01963701fa364b2f042801270a1d0a1b28191e18141702ac17]⟩,⟨2,43092,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13102013a02]⟩,⟨2,18435,0x111011001211,[.raw 2 0x3575f75 10 0x12d0209020306013602]⟩,⟨2,17263,0x2001010101110,[.raw 2 0x3f77757 12 0x13202030401390137012e06]⟩,⟨2,43701,0x101101211000,[.raw 2 0x375dd7f 10 0x13a0201310224022306]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15176.length) := [(7151,0,0),(14094,0,1),(14477,0,2),(14397,0,3),(14482,0,4),(14356,0,5),(14387,0,6),(14358,0,7),(14534,0,8),(14150,0,9),(14431,0,10),(14441,0,11),(14660,0,12),(7398,1,1),(14763,1,2),(14300,1,3),(14476,1,4),(14140,1,5),(14201,1,6),(13984,1,7),(14364,1,8),(14108,1,9),(14471,1,10),(14261,1,11),(14582,1,12),(0x7c9f0,1,34),(0x3bd699,1,47),(6886,2,2),(14357,2,3),(14691,2,4),(14633,2,5),(14616,2,6),(15251,2,7),(14437,2,8),(14035,2,9),(14014,2,10),(13996,2,11),(13667,2,12),(7198,3,3),(14426,3,4),(14423,3,5),(14386,3,6),(14400,3,7),(14405,3,8),(14377,3,9),(14387,3,10),(14397,3,11),(14414,3,12),(0xb936b,3,14),(1771,3,16),(0x9f70e,3,22),(2324,3,31),(26452,3,40),(0x1dad87,3,43),(0x39d39,3,46),(0x744f5,3,59),(7077,4,4),(14294,4,5),(14259,4,6),(13928,4,7),(14166,4,8),(14754,4,9),(14557,4,10),(14711,4,11),(14712,4,12),(0x625ec,4,34),(6145,4,40),(7193,5,5),(14319,5,6),(14172,5,7),(14418,5,8),(14481,5,9),(14438,5,10),(14511,5,11),(14655,5,12),(7184,6,6),(14189,6,7),(14391,6,8),(14496,6,9),(14469,6,10),(14564,6,11),(14608,6,12),(6826,7,7),(14308,7,8),(14718,7,9),(14633,7,10),(14771,7,11),(15042,7,12),(7157,8,8),(14770,8,9),(14473,8,10),(14504,8,11),(14304,8,12),(6976,9,9),(14337,9,10),(13986,9,11),(14216,9,12),(7208,10,10),(14248,10,11),(14171,10,12),(0x205895,11,11),(14367,11,12),(0x7010f1,11,36),(0x5cb5c,11,46),(0x15664a,11,47),(0x240152,11,59),(7019,12,12),(0x2c281,12,47),(0x7dd4a,13,35),(0x1b428,13,46),(0x3a706,13,51),(0xbe307,17,34),(0x2230d,22,57),(43958,24,57),(0x3d18b,25,55),(0x1f2a58,26,34),(3499,26,43),(0xae744,26,46),(0x25f68,26,59),(0x41943,28,57),(0x630a0,29,43),(0x390d8,29,46),(0x2c9fb,29,59),(47972,31,57),(0x16202f,32,34),(33573,32,57),(0x2e600,33,34),(0x27351f,34,47),(0x34b3ae,34,49),(0x349fd,34,53),(0x300c3a,34,55),(0x176d4d,35,43),(0x7d18b,35,46),(0x979b7,35,59),(0x3b9b7c,36,53),(0xc80f5,36,55),(1718,40,40),(9417,40,53),(7124,40,54),(43102,40,56),(1126,40,57),(0xd5e38,43,47),(0x397ab,43,51),(0x1a749,43,53),(0xfd990,46,47),(0xc8237,46,51),(0x1395b5,47,49),(77039,47,50),(22985,47,57),(0x14ade3,47,59),(0xc920f,49,49),(0x7b135,49,54),(82233,49,57),(0x2b6d9,51,56),(0x11d892,51,59),(0x4b6bb,53,56),(0x53e84,53,57),(0x12bf9a,53,59),(0x127a88,54,59),(0x1b867,58,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(577,![0,40,-14,0,24,-6,-6,-17,-18,-18,4,13,18]),(453,![4,7,-40,0,22,12,12,40,8,-19,-12,-16,-28]),(52,![21,-21,8,0,-3,12,12,23,-13,-22,-23,40,25]),(1368,![29,25,-9,0,-21,5,5,9,-27,40,-2,15,-20])]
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
theorem conclusion : AffineWireTree.Solves t15176 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15176

namespace W113Vega13.C00.N15178
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15178
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15178.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0xdbd5b53c2b7fa87aa,0x2000100110100,[.raw 2 0x3fdf5df 10 0x13602012b020b020306]⟩,⟨2,0x14eafbb4a0adf351d0,0x2000100111100,[.raw 2 0x3fdf55f 10 0x136020304012b020b04]⟩,⟨2,0x1afc338f558872939e,0x1000100110200,[.raw 2 0x1fdf5ff 10 0x13602012d0209020306]⟩,⟨2,0xadf1264833d8ad282,0x1000100111200,[.raw 2 0x1fdf57f 10 0x136020304012d020904]⟩,⟨2,0x434509b9b48338e6f6,0x110201000110,[.raw 2 0x35fdfd7 8 0x134020138020004]⟩,⟨2,0xab035e590b848e28e,0x2100100111100,[.raw 2 0x37df55f 10 0x136020b020306012b02]⟩,⟨2,0x592e22f1776499262,0x110102000110,[.raw 2 0x35dffd7 10 0x1340201380133012d06]⟩,⟨2,0x23b07e353da1c7da10,0x1000210101100,[.raw 2 0x1ff775f 22 0x13a02012a01290128012701261421461d141a01af11]⟩,⟨2,0xfb1478b8e3ad83038,0x1001210111000,[.raw 2 0x1f7757f 8 0x138020134020004]⟩,⟨2,0x2b5dd9dcca6ed2970,0x1000100111201,[.raw 2 0x1fdf57d 12 0x1360203020006012f020904]⟩,⟨2,0xb5dc4604ce3e050a0,0x1001102110000,[.raw 2 0x1f5f5ff 35 0x1c83a01963901963701af364b2f0328072701961d1e191e180a17039017012d020304]⟩,⟨2,0x32cadef41d41b3b56,0x110012001110,[.raw 2 0x35f7f57 26 0x12f0203040a3a6e374b361930022a221d28170a140a1201d213]⟩,⟨2,0x85fd42c1f71da25e0,0x2011010000111,[.raw 2 0x3d77fd5 10 0x1310201390224020b06]⟩,⟨2,0x18724571a39efb8dea,0x2001010100110,[.raw 2 0x3f777d7 8 0x13202012e020004]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15178.length) := [(0xdabffc891e5496c22,0,40),(0xd81b2292a2d04d2b20,3,33),(0x18971f88f0d161542e,3,38),(0x12affa9df1ac08ea32,3,39),(0x1457b159b858c57be,3,40),(0x126c7313ac76d57fee,3,42),(0x16c31a841254b409b8,11,13),(0x3fc45bcb14e58d4e4,11,15),(0x3e887527cffa800e48,11,16),(0x53585d4826d91363c4,11,33),(0x8283e85806bd29aee,11,41),(0x51489dbe8bf054f34,11,46),(0x7595e0f7bda2fc1b4e,11,54),(0x43074b76e3c8a7e96,13,47),(0x3d6474bab408f84a48,13,57),(0x1c5199820440a0654,14,45),(0xf1df7757c57641b36,14,47),(0x6bbbdcbdf97ef2ec04,16,45),(0x1a832064120c8653e0,16,51),(0x176a9c2df4af7e38c2,16,55),(0x312062b9dc4ff1fa9c,17,34),(0x1e3063e0f9632025d4,18,45),(0x11d732672523f3ff46,18,54),(0x17221f8d294e54a198,19,47),(0x3a87e3e98ff753e67c,20,47),(0x1bb769ec331e6a32c0,22,34),(0x423d167fa612bfaab8,22,35),(0x1d8b752800216b0398,23,47),(0x4b47bd8b37aecae768,24,34),(0x50d48cf064c4a4620,24,40),(0xaa29d8a8f02f02d724,24,58),(0x1828721dfe9304c6fa,25,53),(0x461c6c9b99b10487d2,25,55),(0xfad39c4925533930c8,26,34),(0xacc1901baf1a4fac,26,40),(0x9390417d1140acf45c,26,46),(0x3c48ced6b3a5e8df4,26,55),(0xe89a0329244320e60,26,58),(0x2ed222fac3a1bddc50,28,29),(0x42300a249f6fd3e8e8,28,58),(0x11bd610a95011cd3b8,29,29),(0x17d19893ae411c0344,29,31),(0x5df41680e46531cb48,29,34),(0x957af02210df25ce8a,29,44),(0x26b8a748b5094f0294,29,52),(0x7fe88e7b5090d9f3a2,29,53),(0xf42a157fb0d84fd5c,29,58),(0x5945e3a1d42f8d928a,31,45),(0x15c6376151643696400,33,34),(0x9921e4b250849dc70,33,36),(0x18fe5c51addf890b0a,33,48),(0x2e94af85d1ef2f12,33,52),(0x61d7a6c96e1e859090,33,57),(0x7ada26b15df64e58a,33,58),(0x2edf39ccbffa4a03e0,34,38),(0x18d992d07a0afcfeaa,34,42),(0x4fec03bf5756849714,34,53),(0x1092ef326df432c212e,34,54),(0x97b33fcd9197115f0e,35,49),(0x238aa94e8522c9ee96e,36,53),(0x357e2f5dc0cd643a8,39,47),(0x7149b59833203ad4e,39,57),(0xa3e688b6c187872d,40,40),(0x16de6f77d41361d23,40,49),(0xae62ed9682cc505a8,40,51),(0x5249e6337e498f5b1,40,58),(0x9fe5fea576cab747c,41,47),(0x8e5ea5b8f3d66d750,41,57),(0x1967b5b5feb0eabe0b,43,47),(0x88dd07611c21dba42d,43,53),(0x10ee3acfa5e2169bbf7,44,58),(0xc864940a37f57b291c,45,58),(0x47552eec3b5547c2f8,46,46),(0xe9c2dbdcf1583d81d7,46,47),(0xaee6ae435f5081d648,46,54),(0x22cf250cb6191c4420,46,57),(0x656b767bfdecda4532,49,49),(0x79b58b6ea5ed4e7363,53,58)]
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
theorem conclusion : AffineWireTree.Solves t15178 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15178

namespace W113Vega13.C00.N15179
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15179
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15179.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x2aecef6407bcf58945c,0x1000100121100,[.raw 2 0x1fdf75f 12 0x136020304013a0138012d06]⟩,⟨2,0x30afd38d1161a37bf56,0x1000100111200,[.raw 2 0x1fdf57f 10 0x136020304012d020904]⟩,⟨2,0x2259b0c9467e6aad074,0x2000100111100,[.raw 2 0x3fdf55f 10 0x136020304012b020b04]⟩,⟨2,0x6dbd39437888c6a6828,0x110201000110,[.raw 2 0x35fdfd7 8 0x134020138020004]⟩,⟨2,0x2c43138039b95f2f568,0x110102000110,[.raw 2 0x35dffd7 10 0x1340201380133012d06]⟩,⟨2,0x9548126f1431af80f6,0x1001120111000,[.raw 2 0x1f5f57f 6 0x13802012d02]⟩,⟨2,0x3fc1737b5549dcb9fd6,0x1001210111000,[.raw 2 0x1f7757f 8 0x138020134020004]⟩,⟨2,0x3e94501e69e07810da0,0x1001102111000,[.raw 2 0x1f5f57f 23 0x14390a3805360a340530021d0417021402121e13012d02]⟩,⟨2,0x337d4b11fcccbdd7b6e,0x1001102110000,[.raw 2 0x1f5f5ff 12 0x1380137013406012d020304]⟩,⟨2,0xaaa42ccf6a8ba496d68,0x1001010100120,[.raw 2 0x1f777df 10 0x13202013a0224020306]⟩,⟨2,0x47cc902eed187f41bce,0x110101010021,[.raw 2 0x35dddfd 10 0x13a0224040132020304]⟩,⟨2,0x3de8abd2cb9ea1b1b4,0x2100100111100,[.raw 2 0x37df55f 10 0x136020b020306012b02]⟩,⟨2,0x33570ad89518232cb5c,0x110012000111,[.raw 2 0x35f7fd5 23 0x12d0214390a3805360a340530021d0417021402121e13]⟩,⟨2,0x18a522268d482f7dc30,0x110110201110,[.raw 2 0x35d7f57 21 0x52f1422021f021e021d021802100a030f11013702]⟩,⟨2,0xe79a043b4c83583366,0x2111011000011,[.raw 2 0x3575ff5 10 0x12b020b040136020304]⟩,⟨2,0xec14ffe4d147aab118,0x1000110101120,[.raw 2 0x1fd775f 10 0x1320224020306013a02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15179.length) := [(0x5ce350993c64f16920,0,40),(0x117958e2cba63da92228,3,15),(0x408ba723eba1bf5a06c,3,22),(0x24348f600656d76f79e,9,40),(0x17382d51d22998586d8c,11,13),(0x66b9c130638ea9bba3c,11,14),(0x137122bc43727a27c548,11,16),(0xac2ab4bc06584f2a6c,11,17),(0x1beec017fedda01c69c,11,19),(0x7d5c399146f2b5fa120,11,26),(0x1e11b367c77fb2190048,11,33),(0x3c64a5269cf33c46748,13,26),(0x3e524caf7f4114ae446,13,49),(0x142198068434a1ff298a,13,57),(0x3a202d6ace962e8194,14,46),(0xf8c2f58d02b1934ece2,16,49),(0xcf6b56f79895141d30,16,57),(0x3ec5f90d56b9da850ad4,17,34),(0x231d17b26f0fceb9fa8,17,46),(0x2977eb76f34c195b3ae,18,47),(0x535572f999191fe5650,18,54),(0x191f727fafe50693628,18,55),(0x1cb4683e8b7b2d10cf60,18,57),(0x892ebf8b9df3dad6d02,19,47),(0x1bd612a370f1b21d88c,19,54),(0x3e75809ce608eb0adf6,20,57),(0xe31575675f9a34f5ce0,22,34),(0x32bd773bce80991f816,22,57),(0x6a6ee63e564a126d780,24,34),(0x374378021a431b823670,24,36),(0x2832585a06de7c2ea40,25,49),(0x12d54a0bd07213ffe630,26,34),(0xae9379070cfdec8dfc2,26,46),(0x5a163d8b58ea3d22b96,26,49),(0x3160a1416e3af9f0fc,27,34),(0x7eb4dd04b286468ece,27,40),(0x1d8dd9596d95faabe06,27,47),(0x283203f8e57f2835dc0,28,34),(0x10d66c0b30273c19b724,28,36),(0x5276b643ac39fd861c4,29,29),(0xb5d67c3a929a7257ac,29,36),(0x52fe892d45604b4e6,29,40),(0x8b8594f05a816f682c2,29,47),(0x34144ad541cb20d0a28,31,31),(0x25b7eaf6502003bc14c,31,47),(0x231d120ace91f51f7694,32,36),(0xef08f5da1141397e316,33,46),(0x2feee53369416107a12,34,38),(0x864cb5426110abc30e,34,39),(0x568c4c59bd908782766,34,42),(0x37dabd5c29f9a8802684,35,49),(0x1dcb57bbbd8ecea20122,35,50),(0x394be97fad13923e78a8,35,56),(0x10949b436d9f0595d55e,36,53),(0x28b45b555fefcc67e2fc,36,58),(0x23dd5f06660e17883a0,39,47),(0x2061fe355db2af4b1ac,39,57),(0xf557677fcbcc6af94,40,40),(0x635ae3e404d11811f2,40,43),(0xc4207dcd27893143a5,40,49),(0x62d5c6116d87323859,40,50),(0x11edc6070ec3f244ebc,40,55),(0x2afb9c09f2214c98a59,40,56),(0xd48b1ea5bca5da00b2,42,47),(0xe7b49f1ac28426c5f71,46,46),(0x79638c4005d815448bc,46,57),(0xa14570d667973b1374b,46,58),(0x174a1d803df71d5634c9,47,49),(0x102d7d8c347de636e617,47,56),(0x895372a490519d7d28a,49,57),(0xefd04ebce7742a157af,50,53),(0x8d49ee6473e6f09c494,50,55),(0x1f66ec3a668384f76b7c,50,57),(0x20c348e5179ea18dc75,53,56),(0x5ac2ebd406abc9f78d3,54,54),(0x6c9257960e6226c1a56,56,57)]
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
theorem conclusion : AffineWireTree.Solves t15179 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15179

namespace W113Vega13.C00.N15182
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15182
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15182.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x135b493d97e00ea,0x1000100111200,[.raw 2 0x1fdf57f 10 0x1380201360131012c06]⟩,⟨2,0x112827c7117f906,0x2000100111100,[.raw 2 0x3fdf55f 8 0x13802012b020b04]⟩,⟨2,0x10a85fc31a436d8,0x110102000110,[.raw 2 0x35dffd7 8 0x134020133020704]⟩,⟨2,0x2e88eb9b077bd1e,0x1010010001211,[.raw 2 0x1df7f75 8 0x13702012c020904]⟩,⟨2,0x566569b03b35fc,0x2111011000011,[.raw 2 0x3575ff5 8 0x12b020b04013802]⟩,⟨2,0x41d8476f8ba93c,0x110011000210,[.raw 2 0x35f5ff7 10 0x12f0201380209020006]⟩,⟨2,0x17fe73d08d2bcce,0x110012000110,[.raw 2 0x35f7fd7 19 0x12f02053805340533021d0417021602120f0f]⟩,⟨2,0x27c19978822e410,0x2001010100110,[.raw 2 0x3f777d7 8 0x13202012e020004]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15182.length) := [(0x53cac23b2956ab4,0,34),(0x111f9947d42b330c,0,36),(0x11d3c57e4e7fa86,3,40),(0x4d5c157562d13bc,11,19),(0x15209470f09255f6,11,46),(0x158eb1d4541824d6,11,50),(0xe9a9cfbe956d832,11,52),(0x21b93747dc19dbac,11,55),(0x6d05f6db3a5bb7e,11,56),(0x12d4ef4362cec0c,13,25),(0x37115e916fb75a,13,54),(0x92be6798410d26,15,29),(0x1245447c3d0eaf0,16,29),(0x59d9c04c9ef71a,16,51),(0x167c9265170d178,18,34),(0xdedaa6e5794d34,19,51),(0xfc0704682f07b0,24,24),(0xf01055293939f8,24,25),(0x1c5a94994d5003a,24,29),(0x1028340854ac71b4,24,34),(0x13975a0a35ee2e94,24,36),(0x30e9e05eb5c5670,24,46),(0x489303484eb9198,24,47),(0x5c186b85b8e4520,24,50),(0x37def4ec6bc0bd0,24,53),(0x110f8c98b0a54a6,24,54),(0x65ad86bc1f00ee0,24,56),(0x1262cd22954b002,25,29),(0x16ebcecd386fe2,25,40),(0x6902a793479b8,25,54),(0x311f7827bbfb616,25,55),(0xafeb6aaf832506,26,29),(0x5d771fe5d55f014,26,34),(0x3a81ac59e0356b8,26,46),(0x5af999f1d602e02,26,47),(0x97281ba1b94aca,26,50),(0x85e435ae382636e,27,47),(0x710b8fe61386a8c,28,34),(0x158f77193313714,28,36),(0x15c60acc4e705b0,29,29),(0x339fa6fb3b8a38,29,34),(0x83e3985f6f7e2b0,29,36),(0x5d216ea53c4686,29,46),(0x1c8055d699589a5,29,53),(0x50f7529d105b566,29,54),(0x1be41810fa2b755,29,55),(0x53a018883576452,32,47),(0x19ee12f54ab8894,33,34),(0xd24fc203b8c666,34,40),(0x1ecc259175e4395c,34,44),(0x2adf8f95d1ab495a,34,45),(0x12ec1c52e9166e06,34,49),(0x76a3f779b5b27a,36,40),(0x32580095f14c8e18,36,45),(0x10878ba5e63817e2,36,49),(0xb01e7705d56bd48,36,51),(0xd0e2ed0408e1d18,36,53),(0x1335fe2b5266037,38,54),(0x27e1f4728ddf8,39,51),(0xa8c8dc66aeed5,39,53),(0x1c36d741af49b9,40,51),(0x6e4a9273e5697d,40,53),(0x64c70e1e0e5f1e,40,54),(0x2d853ce740a111,41,51),(0x340be9e211cc64c,43,44),(0xe0a060bf8d69c1,43,51),(0x199655d402420005,44,46),(0xa92fb7def9e2a63,44,50),(0x5f8d1494461051e,44,52),(0x185e044a3ff5209,44,54),(0x5c20417bc9c5d0c,45,50),(0x5b434f2b63a3558,45,55),(0x3b83bfb5b6cbfda,46,56),(0x4b9963230d1fcf2,47,47),(0x4fe2a7286321196,47,51),(0x2352b5a914e545f,47,53),(0x93ec1f8779769e9,49,54),(0xa28d06f0d0b9c6,50,51),(0xad6bbe99ee4cf3,50,53),(0xbb484f71624dae,51,52),(0x3d3f1397c7573e3,52,53),(0x32b141759876e3e,53,53),(0x7cda8448e37acbc,54,56),(0xae7147d89e9ed39,55,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 83
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t15182 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15182

namespace W113Vega13.C00.N15183
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15183
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15183.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x21270743b00d37150a2,0x110102000110,[.raw 2 0x35dffd7 8 0x134020133020704]⟩,⟨2,0x15c11984aa9b8108bbc,0x1020100111100,[.raw 2 0x1fdf55f 8 0x135020c04013802]⟩,⟨2,0x22029a7340d4f3edd36,0x1010010001211,[.raw 2 0x1df7f75 8 0x13702012c020904]⟩,⟨2,0xfbb918ceaa39a3943e,0x110012000110,[.raw 2 0x35f7fd7 29 0x12f020535053419330532053105301424041d02180617021406122819]⟩,⟨2,0x35516fbc9b4b7ccb774,0x1001010200110,[.raw 2 0x1f77fd7 23 0x132020138013601350133012e012c0224022202000213]⟩,⟨2,0xa1e6bcd1bf1d1886c4,0x121011000011,[.raw 2 0x3775ff5 8 0x138020135020c04]⟩,⟨2,0x8158d8210cf871ce32,0x111012000011,[.raw 2 0x3577ff5 29 0x138020f37053523343c330a320a2f0f2e142c3c24021e041a0e183c19]⟩,⟨2,0x4ae6bca60b0eefe75c,0x1001012111001,[.raw 2 0x1f7757d 8 0x133020704013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15183.length) := [(0x78bd603654aeb4d1d6,3,40),(0x168f2b8dcf7cb3791e46,3,49),(0x169796c5b229b8df630,11,19),(0x429eeb288711c425e98,11,25),(0x20a0c812f09d1cbcf0c,11,36),(0x1fb254c9c014bc630c,11,42),(0x731b6ea010216a8a99c,11,52),(0x85f3c895d91cd35568a,11,55),(0x62f777d149098d7f60,13,25),(0x5f92b39edd0abe59d0,13,29),(0x25d412ec46cd7ec21ec,13,36),(0x25af6a152f5c3429e00,13,55),(0x88e3ef0497df72626d4,14,34),(0x198cc08e112017fbe04,15,34),(0x1d0251925f14841e712,15,44),(0x1056cf3ad2c14707c28,15,55),(0x2b5852ee4ad1b0f4fa6,16,44),(0x57c4af0a2120911be6a,17,46),(0x2a703cd647f6ef378c6,17,50),(0x1a4412d22f421cebdea,17,52),(0x2b692c52dd109a142c6,18,46),(0xe08f3b306795899206,19,44),(0x12314251258229741c4,19,51),(0x10f001d8564424a47f6,19,55),(0x24304d76afd8704d740,20,47),(0x1ab95f46416b9e6bde0,21,34),(0xa98d862e1bb0a15812,23,56),(0xa22c2d8268a6c2a9f0,24,24),(0x1f5952fe513bcdc5358,24,25),(0x1beebf0dbf2c7c473c4,24,29),(0xba49b8a15194e2a4bec,24,34),(0xe454ea66300256903a4,24,36),(0x1648cfbc9a391fda146,24,46),(0x3c2b107370b3aad5160,24,47),(0xb38f0fe4c30369d928,24,50),(0x26db8a54a0ccd129890,24,53),(0x9201f045ef69bf3f038,24,54),(0x37bedccf213f0e62f8,25,26),(0x95bea7558466f1656c,25,29),(0x1e32637bc660e839dd4,25,47),(0x21e5c4f05baea54af3a,25,51),(0xef695810b201ab6540,26,29),(0x6f61ae199285f81a0b4,26,34),(0xa95f36c12fc086b83cc,26,46),(0xd16047e3a4fefa9c0ee,26,50),(0x338f631b8d2b0304e78,26,55),(0xc03596b4c3eb8a06b4,29,29),(0x27cc2bb2ffd899e9de2,29,47),(0x1e6ca1dd43e7f30dd26,29,49),(0x4065d085e04b1907b34,29,50),(0x17d3c8a3a68120f432c,29,56),(0x4bf2be3d93b634f308,30,53),(0x23350e05bd8eece386,32,47),(0x7b151f4849603561478,33,34),(0x3d5e101f69bf09cb4a6,33,44),(0x2b0ff199b4fb7ac1d04,33,47),(0xba07aa617600dcfe94,33,49),(0x1b9d32b197380f95364,33,55),(0xe8baef04af2fa47d1c,34,40),(0x16248d3024030dd97ca0,34,44),(0x2f82faa32e38794e3ba,34,49),(0xb90d2d69f9383fabea4,34,55),(0xd7a7694a053a8899de,35,44),(0x10689f67eeebd1bcd64,36,40),(0x125f3d4dfe7504f8f240,36,44),(0x3ce746137d133f568360,36,49),(0xc3c91b806c70375a4a0,36,51),(0x42eee8d111ee514a51,38,47),(0x84354a48df1ed5052,39,47),(0x26c657fd93e45fee6,40,40),(0x499c1457261afc8639,40,51),(0x96929ae471b92b5efc,40,53),(0x679a71190bc378739a,40,54),(0x1ac328d3a1fc8e3d6d,41,51),(0x1a8682e3374dd34d355,44,44),(0x308f281ec982d2f727c,44,46),(0x34f78722354226690d7,44,55),(0xf845e150558a7c8e3fb,45,55),(0xb862e5e8ee607c992ea,47,52),(0x37bd7641289b67d8bbc,49,54),(0xa906fc488fcd4700507,50,50),(0x2dba707eef87ab9d69e,53,53),(0x1ab49ef123c1e82e545,55,55),(0xc435f90242769a079c4,56,56)]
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
theorem conclusion : AffineWireTree.Solves t15183 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15183

namespace W113Vega13.C00.N15187
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15187
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15187.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x640de,0x1001010200110,[.raw 2 0x1f77fd7 19 0x13202013701360135012e022402230400020f]⟩,⟨2,0x2b14a,0x1000120101100,[.raw 2 0x1fdf75f 10 0x13a020139020b020006]⟩,⟨2,42546,0x1000210101100,[.raw 2 0x1ff775f 22 0x13a02012a01290128012701261421461d141a01af11]⟩,⟨2,13791,0x1010010201111,[.raw 2 0x1df7f55 12 0x13102240223020308013702]⟩,⟨2,0x1bca9,0x110102000110,[.raw 2 0x35dffd7 8 0x134020133020704]⟩,⟨2,19710,0x1001010200111,[.raw 2 0x1f77fd5 19 0x132020004013701360135012e02240223020d]⟩,⟨2,31655,0x110101211001,[.raw 2 0x35ddd7d 19 0x13701360135012e022402230400020f013202]⟩,⟨2,0x2a286,0x110012000111,[.raw 2 0x35f7fd5 31 0x12d025a3a14391e370a350a3469331932282e0127201d0a181e0332017d1b]⟩,⟨2,19507,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15187.length) := [(8681,0,0),(18155,0,1),(17833,0,2),(17511,0,3),(17606,0,4),(17358,0,5),(17377,0,6),(17413,0,7),(17391,0,8),(17793,0,9),(17123,0,10),(17730,0,11),(18142,0,12),(49567,0,24),(0x1ac19,0,40),(0x2b6f7e,0,53),(7902,1,1),(16735,1,2),(17341,1,3),(17582,1,4),(18170,1,5),(18092,1,6),(18379,1,7),(18089,1,8),(16923,1,9),(18518,1,10),(17129,1,11),(15902,1,12),(0x1c4eef,1,49),(0xffda0,1,58),(8581,2,2),(17394,2,3),(17617,2,4),(17851,2,5),(17767,2,6),(18034,2,7),(17764,2,8),(17316,2,9),(17951,2,10),(17392,2,11),(16861,2,12),(0x2cd3be,2,34),(8813,3,3),(17579,3,4),(17635,3,5),(17627,3,6),(17690,3,7),(17610,3,8),(17564,3,9),(17667,3,10),(17488,3,11),(17339,3,12),(14150,3,29),(0x7fcb7,3,43),(0xf1b2f,3,49),(6213,3,52),(0xe8c23,3,53),(13501,3,54),(0x11c293,3,55),(0x211383,3,57),(8772,4,4),(17584,4,5),(17586,4,6),(17481,4,7),(17593,4,8),(17501,4,9),(17550,4,10),(17551,4,11),(17546,4,12),(8655,5,5),(17322,5,6),(17351,5,7),(17361,5,8),(17828,5,9),(17236,5,10),(17746,5,11),(18204,5,12),(8664,6,6),(17495,6,7),(17339,6,8),(17818,6,9),(17258,6,10),(17704,6,11),(18116,6,12),(8475,7,7),(17450,7,8),(17648,7,9),(17169,7,10),(17730,7,11),(18125,7,12),(8694,8,8),(17798,8,9),(17227,8,10),(17693,8,11),(18115,8,12),(8629,9,9),(17989,9,10),(17377,9,11),(16893,9,12),(0x2c07b5,9,34),(8534,10,10),(17771,10,11),(18470,10,12),(8718,11,11),(17141,11,12),(0x5f8173,11,34),(0x7360f5,11,36),(0x3a06d,11,43),(0x32fa4d,11,45),(0x274c1d,11,46),(0x375198,11,51),(0x9efc1,11,53),(0x3d0c36,11,54),(7971,12,12),(0x3dd0c,12,47),(0x20709,13,51),(0x937ab,15,47),(30085,16,58),(0x52a1b,19,47),(0x342e3,22,58),(0x1a73bc,24,34),(0x160978,24,36),(0x402de,24,45),(0x52b99,24,46),(82918,24,54),(0x2c246,25,47),(0x730ca,25,49),(0x4e217,25,51),(0x20d47,26,26),(0x79f27,26,47),(93677,26,49),(0x19cdc,26,50),(12488,26,51),(28830,26,54),(41093,26,58),(0x43be1,33,47),(56171,33,58),(0x3dbf6b,34,49),(0x19629,34,50),(0x26d583,34,51),(0xd2f33,34,53),(0x20ae3e,34,55),(0x3e4c0,35,56),(0x12f8f0,36,47),(0x2b5347,36,49),(0x28eb71,36,51),(0x180ff3,36,56),(39985,40,51),(14106,40,54),(0x4f612,44,47),(0x5e17f,45,46),(0xd64b5,45,47),(0x113df9,45,53),(0x210d7e,46,49),(0x1e3731,46,51),(0x213b47,46,53),(0x88d6a,46,54),(0x1607ac,46,55),(0xe45d1,46,56),(0x3be85,47,47),(0x186e54,47,49),(0x8b5dd,48,58),(0x1862f0,49,54),(0x6e94e,49,57),(0xb8407,51,54),(0x20cee,51,57),(0x811ac,53,56),(0x66702,54,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(636,![9,-40,-27,-8,7,7,3,40,4,-3,18,-7,-29]),(100,![10,23,-9,2,18,-17,-1,40,-5,3,-39,6,8]),(173,![40,-8,21,-25,2,3,-3,-2,8,-23,-4,9,7]),(1853,![16,-38,-11,-3,-4,18,16,2,16,-21,23,-11,-40]),(2600,![40,-3,23,0,-2,-9,-12,-3,0,-19,11,11,17])]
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
theorem conclusion : AffineWireTree.Solves t15187 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15187

namespace W113Vega13.C00.N15188
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15188
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15188.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,23523,0x1001010101120,[.raw 2 0x1f7775f 10 0x132020304013a022404]⟩,⟨2,0x1abae,0x1001010200110,[.raw 2 0x1f77fd7 19 0x13202013701360135012e022402230400020f]⟩,⟨2,0x346b2,0x1001010100120,[.raw 2 0x1f777df 10 0x13202013a0224020306]⟩,⟨2,0x23751,0x110102000110,[.raw 2 0x35dffd7 8 0x134020133020704]⟩,⟨2,31197,0x110101011021,[.raw 2 0x35ddd7d 10 0x13a0224020306013202]⟩,⟨2,92172,0x1020110101100,[.raw 2 0x1fd775f 10 0x1380135012b06013a02]⟩,⟨2,0x25938,0x110012000110,[.raw 2 0x35f7fd7 29 0x12f020535053419330532053105301424041d02180617021406122819]⟩,⟨2,56733,0x110101010021,[.raw 2 0x35dddfd 10 0x13a0224040132020304]⟩,⟨2,13382,0x1012010000111,[.raw 2 0x1df7fd5 8 0x131020137020304]⟩,⟨2,62405,0x1010010201111,[.raw 2 0x1df7f55 12 0x13102240223020308013702]⟩,⟨2,5351,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,60785,0x120100111100,[.raw 2 0x37df55f 8 0x135020b04012b02]⟩,⟨2,31116,0x121001010011,[.raw 2 0x377ddf5 10 0x13a0201380135012b06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15188.length) := [(7961,0,0),(16109,0,1),(16166,0,2),(15031,0,3),(15303,0,4),(14928,0,5),(14205,0,6),(14399,0,7),(14852,0,8),(14710,0,9),(15048,0,10),(15458,0,11),(15584,0,12),(0x29239,0,45),(0x163a35,0,46),(7395,1,1),(14883,1,2),(15640,1,3),(15610,1,4),(15389,1,5),(14858,1,6),(16330,1,7),(15197,1,8),(14679,1,9),(15657,1,10),(15189,1,11),(13767,1,12),(0x1cc7dc,1,49),(8219,2,2),(14545,2,3),(15727,2,4),(15535,2,5),(15080,2,6),(13895,2,7),(15177,2,8),(13515,2,9),(15440,2,10),(15024,2,11),(15014,2,12),(0x1a89ee,2,46),(7289,3,3),(14864,3,4),(15594,3,5),(14685,3,6),(17076,3,7),(14448,3,8),(16324,3,9),(14133,3,10),(14591,3,11),(15211,3,12),(0x1fdced,3,49),(0x108740,3,51),(8384,4,4),(14492,4,5),(14785,4,6),(15276,4,7),(14774,4,8),(15014,4,9),(14063,4,10),(16023,4,11),(15557,4,12),(8241,5,5),(14806,5,6),(14048,5,7),(14694,5,8),(14852,5,9),(15602,5,10),(14622,5,11),(14571,5,12),(8174,6,6),(14533,6,7),(15224,6,8),(15148,6,9),(14655,6,10),(14603,6,11),(16230,6,12),(8245,7,7),(14728,7,8),(17048,7,9),(14831,7,10),(16401,7,11),(15007,7,12),(7797,8,8),(15506,8,9),(15078,8,10),(15282,8,11),(15931,8,12),(8202,9,9),(15644,9,10),(15612,9,11),(13989,9,12),(7531,10,10),(14616,10,11),(15650,10,12),(7887,11,11),(15034,11,12),(7687,12,12),(0x1a50e,13,54),(0x27b82,15,47),(0x3ed93,16,47),(0x6e92f,16,56),(83403,21,56),(66516,22,56),(0x1c3d29,24,34),(0xe9aeb,24,36),(0x1e41b,24,43),(0x594c9,24,46),(0x1dc22,24,54),(0x25804,25,47),(0x31002,25,56),(0x5bf4b,26,47),(0x64abc,27,34),(0x4cbd5,27,47),(0x19a09,28,46),(1934,29,40),(0x1cbd9,29,47),(3556,31,40),(93469,32,56),(0x341e2,33,46),(0x2940b,33,47),(5905,33,56),(0x45ef1,34,44),(0x5089c3,34,49),(0x54f681,34,51),(0xab33f,34,52),(0x84f19,34,53),(0xd0d56,34,55),(0xb78ad,35,49),(0x35c5ba,35,56),(0xff322,36,47),(0x436a89,36,49),(0x12e58b,36,51),(0x178e91,36,53),(0x28b74c,36,56),(0x1e158f,36,58),(1902,40,54),(0x36ad7,43,49),(0x165e3a,43,51),(65548,43,56),(0x7c4cd,45,45),(0x72121,45,53),(0x39e11,46,51),(5186,46,53),(0xa7cee,46,54),(0x1d68c,46,58),(0x15bf8d,47,49),(0x169c1d,47,50),(0xf0eb9,47,53),(0x42b39,47,57),(0x47791,48,49),(0xaaafb,49,49),(0x38070,49,50),(0xce19d,49,54),(56492,50,50),(0xeac46,50,51),(0xa4183,51,56),(0xa7d72,51,57),(0xd012b,52,56),(0x48a49,53,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(927,![19,8,16,-2,40,-18,-13,8,-5,-13,-16,22,3]),(187,![25,-38,-6,-36,8,16,3,40,15,-16,7,-17,-22]),(658,![15,-2,31,-11,-5,15,6,-40,-5,-39,5,-20,10]),(4413,![0,2,1,1,0,4,-3,0,-2,0,0,0,-4]),(1012,![4,18,8,15,3,39,-32,3,-23,3,4,-1,-40]),(323,![27,36,40,22,30,-33,-12,-32,-11,-23,-25,26,21]),(339,![7,-20,17,-40,5,7,-5,-25,22,-14,13,6,-2]),(19998,![2,0,2,0,0,4,0,0,-3,-2,-1,-2,-2]),(564,![8,-21,-7,40,12,-3,11,-7,12,-24,29,10,-29]),(261,![40,15,0,0,-23,-3,-40,20,10,8,23,5,-8])]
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
theorem conclusion : AffineWireTree.Solves t15188 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15188

namespace W113Vega13.C00.N15190
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15190
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15190.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 7 → CachedRows.Data := ![⟨2,0x81c0805,0x110101000120,[.raw 2 0x35ddfdf 8 0x13402013a020004]⟩,⟨2,0x1cf5a3a4,0x1001010200110,[.raw 2 0x1f77fd7 27 0x1320205390a360a350533052c0128282428230621041d021c2817]⟩,⟨2,0x8d678cc,0x110102000110,[.raw 2 0x35dffd7 8 0x134020133020704]⟩,⟨2,0x734be23,0x120100111100,[.raw 2 0x37df55f 8 0x135020b04012b02]⟩,⟨2,0xe10ea4,0x110011000210,[.raw 2 0x35f5ff7 23 0x12f020f3905350a3305310221061d021a081802151913]⟩,⟨2,0x4d1622b,0x1100110201100,[.raw 2 0x17d7f5f 21 0x138020a3505330532052b1423021f061d02190f11]⟩,⟨2,0xcb769a,0x11001210011,[.raw 2 0x3d7ddf5 21 0xa3505330532052b1423021f061d02190f11013802]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15190.length) := [(0xe9d0f,0,0),(0x1d3218,0,1),(0x1d3289,0,2),(0x1d3435,0,3),(0x1d2fed,0,4),(0x1d357d,0,5),(0x1d3808,0,6),(0x1d3485,0,7),(0x1d2fbd,0,8),(0x1d34c1,0,9),(0x1d3434,0,10),(0x1d37e3,0,11),(0x1d34e4,0,12),(0x57e456dd,0,34),(0x5b2eea55,0,46),(0x2aa5f20f,0,53),(0xcb60535,0,57),(0xe9ad8,1,1),(0x1d2cd1,1,2),(0x1d35fd,1,3),(0x1d35e1,1,4),(0x1d3438,1,5),(0x1d3527,1,6),(0x1d3303,1,7),(0x1d3667,1,8),(0x1d35c9,1,9),(0x1d32a8,1,10),(0x1d34f1,1,11),(0x1d3796,1,12),(0xce4f9b02,1,49),(0xe9904,2,2),(0x1d356e,2,3),(0x1d36b7,2,4),(0x1d3827,2,5),(0x1d34be,2,6),(0x1d331c,2,7),(0x1d351d,2,8),(0x1d32fd,2,9),(0x1d38db,2,10),(0x1d3034,2,11),(0x1d3525,2,12),(0xe9be1,3,3),(0x1d3041,3,4),(0x1d344f,3,5),(0x1d36b4,3,6),(0x1d3412,3,7),(0x1d3117,3,8),(0x1d31d9,3,9),(0x1d3143,3,10),(0x1d3230,3,11),(0x1d36bf,3,12),(0xe9c8a,4,4),(0x1d3738,4,5),(0x1d322c,4,6),(0x1d3169,4,7),(0x1d2fd8,4,8),(0x1d330e,4,9),(0x1d368b,4,10),(0x1d3120,4,11),(0x1d33f0,4,12),(0xe9a3d,5,5),(0x1d32a2,5,6),(0x1d346f,5,7),(0x1d31e5,5,8),(0x1d312e,5,9),(0x1d3475,5,10),(0x1d33b2,5,11),(0x1d3388,5,12),(0xe9aff,6,6),(0x1d367e,6,7),(0x1d31a7,6,8),(0x1d338c,6,9),(0x1d3122,6,10),(0x1d3729,6,11),(0x1d3547,6,12),(0xe9ae2,7,7),(0x1d324f,7,8),(0x1d3645,7,9),(0x1d336b,7,10),(0x1d352e,7,11),(0x1d34c1,7,12),(0x89d16e34,7,57),(0xe9de3,8,8),(0x1d3784,8,9),(0x1d3577,8,10),(0x1d3218,8,11),(0x1d3020,8,12),(0xe9c04,9,9),(0x1d32cf,9,10),(0x1d379c,9,11),(0x1d322e,9,12),(0xe9bda,10,10),(0x1d329b,10,11),(0x1d307a,10,12),(0xe9ca0,11,11),(0x1d34b5,11,12),(0x3f89b688,11,56),(0xe9b68,12,12),(0x57353d9,13,53),(0x6bcdf2c,13,54),(0x3dfee80,15,46),(0xeb39e8a,15,47),(0x6c3f544,15,57),(0x1d188f2c,16,47),(0x4160196,16,49),(0x3215841,23,47),(0x541d0e8,23,49),(0x1f7c8bd,24,29),(0x9a3cc9da,24,34),(0xba7b3a1a,24,36),(0x1e6ed98a,24,46),(0x1a404bcb,24,47),(0x4be1fb1,24,52),(0x868622,24,53),(0x2330c11b,24,54),(0x6257ccf,24,57),(0x31ad38d5,24,58),(0x5aeba99,25,49),(0x607d4ed,25,53),(0x2db1635,25,54),(0x92cb03,26,34),(0x78d0216,26,47),(0x2394d7c,26,57),(0x9c1d097,27,46),(0x27c74e,29,40),(0x6499a4e,29,46),(0x24d37697,29,56),(0x49f38c5,29,58),(0x17814c15,31,47),(0x799d851,31,49),(0xb8306cb,32,46),(0x2a4eb63f,34,45),(0x4343bfde,36,46),(0x11699df02,36,47),(0x7ff9ca19,36,49),(0xc4f24067,36,51),(0x31db58e5,36,54),(0x79943a07,36,55),(0x6adf1331,36,57),(0x9084c5,39,49),(0x2954b,40,40),(0x22e730b,40,46),(0x3d0dbb7,40,51),(0x36fe10b,40,53),(0x48d7f34,40,54),(0x1b85488,40,55),(0x1f052a87,43,49),(0x1101c47e,44,46),(0xfb00f36,44,53),(0x4eb6b9,45,46),(0x1827eaf7,45,53),(0x22229c16,45,57),(0x3466a616,46,49),(0x3f538d2,46,53),(0x134d4104,46,57),(0x6df93340,47,58),(0xb8fbac0,49,54),(0x5060e7b,49,56),(0x2dec6c72,49,57),(0x3a2de744,49,58),(0x3c25431,51,53),(0x5492a4f0,51,56),(0x646eb5d2,51,58),(0x23bba0f5,53,53),(0x540f7053,53,57),(0x1c3e538,54,55),(0x2dadd68,55,58),(0x3a48b074,56,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x6f83b,![20,4,14,1,40,-13,-18,17,-1,-10,-7,22,-6]),(0x211a35,![22,-40,5,-21,0,2,13,13,17,-8,20,-15,-17]),(0xce2ad,![40,8,-10,1,-18,4,6,-23,-8,-14,3,21,1]),(0x7d2da,![26,-20,12,-3,40,13,0,12,-38,-17,8,13,4]),(0x4dcdd,![21,-40,-7,-30,-5,-3,-2,13,32,25,28,17,-31]),(0x209b2,![10,-38,19,25,-40,13,22,1,-5,-21,11,-31,2]),(0x22ace,![32,0,-35,18,-30,-10,33,25,-17,21,-30,40,20])]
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
theorem conclusion : AffineWireTree.Solves t15190 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15190

namespace W113Vega13.C00.N15191
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15191
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15191.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,37718,0x110101011201,[.raw 2 0x35ddd7d 10 0x13a0204020306013202]⟩,⟨2,0x69ccc,0x1001010200110,[.raw 2 0x1f77fd7 27 0x1320205390a360a350533052c0128282428230621041d021c2817]⟩,⟨2,24873,0x110101010201,[.raw 2 0x35dddfd 10 0x13a0204040132020304]⟩,⟨2,0x3538d,0x110102000110,[.raw 2 0x35dffd7 8 0x134020133020704]⟩,⟨2,0x25d81,0x120100111100,[.raw 2 0x37df55f 8 0x135020b04012b02]⟩,⟨2,19897,0x110011000210,[.raw 2 0x35f5ff7 27 0x12f02053a0a3905350a3305310221041d021a0818021602131917]⟩,⟨2,75465,0x1100110201100,[.raw 2 0x17d7f5f 27 0x13802053a0a361e350a340a330532052b28230e1d0c1904162d17]⟩,⟨2,35685,0x11001210011,[.raw 2 0x3d7ddf5 27 0x53a0a361e350a340a330532052b28230e1d0c1904162d17013802]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15191.length) := [(5052,0,0),(10175,0,1),(9298,0,2),(9564,0,3),(9474,0,4),(8948,0,5),(9983,0,6),(9706,0,7),(9211,0,8),(10095,0,9),(9642,0,10),(9528,0,11),(9465,0,12),(0x2dd6c9,0,46),(0x1c3df,0,53),(0x3372ea,0,58),(4136,1,1),(8005,1,2),(9995,1,3),(9971,1,4),(9763,1,5),(10184,1,6),(10001,1,7),(9916,1,8),(10134,1,9),(10053,1,10),(9963,1,11),(9952,1,12),(4472,2,2),(9842,2,3),(10016,2,4),(10488,2,5),(9429,2,6),(9676,2,7),(10234,2,8),(9268,2,9),(9814,2,10),(9892,2,11),(9959,2,12),(4740,3,3),(9447,3,4),(9382,3,5),(9539,3,6),(9523,3,7),(9424,3,8),(9593,3,9),(9492,3,10),(9484,3,11),(9470,3,12),(59251,3,13),(0xd729d,3,24),(0x6c8c4,3,26),(0x3aeec,3,29),(0x245ef0,3,34),(0x519661,3,47),(0x21fc1e,3,49),(0x1a9297,3,50),(0xd20f0,3,57),(4732,4,4),(9468,4,5),(9461,4,6),(9472,4,7),(9474,4,8),(9460,4,9),(9450,4,10),(9474,4,11),(9479,4,12),(4969,5,5),(9014,5,6),(9302,5,7),(9683,5,8),(8964,5,9),(9355,5,10),(9481,5,11),(9503,5,12),(4954,6,6),(9651,6,7),(9253,6,8),(9982,6,9),(9616,6,10),(9522,6,11),(9464,6,12),(4790,7,7),(9402,7,8),(9720,7,9),(9536,7,10),(9500,7,11),(9485,7,12),(0x2243b7,7,51),(4778,8,8),(9240,8,9),(9391,8,10),(9444,8,11),(9475,8,12),(5057,9,9),(9621,9,10),(9536,9,11),(9487,9,12),(4755,10,10),(9482,10,11),(9453,10,12),(4732,11,11),(9477,11,12),(0x3dc361,11,36),(4325,11,40),(0xd2ed3,11,57),(4729,12,12),(552,13,40),(84524,24,29),(0x2468be,24,34),(0x2d8b9b,24,36),(0xbbb19,24,46),(0x76dba,24,47),(0x6f7d1,24,54),(0x40c75,24,55),(0xddb1b,26,34),(0x1dc34,26,47),(2126,26,54),(5516,29,40),(0xf1c7c,29,47),(49365,29,53),(39515,29,57),(68673,29,58),(7446,31,46),(0x2e1a9,32,46),(89220,33,46),(0x36d15,33,57),(87034,34,40),(0xcbe78,34,45),(0x73dcc,34,47),(0x91db1,34,51),(0x22af02,34,58),(0xcf906,35,53),(0x4efbb6,36,47),(0x41cf6b,36,49),(0x337db3,36,51),(0x11b644,36,53),(0x38df3,36,54),(0x1f67cf,36,58),(596,40,40),(34510,40,46),(19841,40,53),(53511,40,54),(55551,40,58),(0x4508c,43,49),(0x4f5d2,44,46),(0x70ead,45,53),(0xf2566,46,47),(0xe87e7,46,51),(0x307a9,46,53),(0x8de6e,46,54),(0x1d8b6,46,57),(0x3343c,46,58),(0x259c35,47,47),(0x1454a4,47,49),(0xd0db5,47,50),(0x1cb9e2,47,57),(0x15bd6c,49,50),(0xa3be7,49,51),(0x59037,49,52),(0x8cb39,49,54),(0x31338,51,53),(0x1ffbf,51,54),(0x31a78,51,56),(5058,51,58),(0x23f36,53,53),(0x330e8,53,54),(0xe2b17,53,58),(0x345eb,55,56),(13451,57,57),(0x24157,57,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x1e75a,![2,0,1,0,4,-1,-1,2,0,-1,-1,2,-1]),(0x20192,![1,-4,-1,0,1,3,4,1,-1,-1,-1,-1,-4]),(1527,![38,15,-40,6,-2,-35,32,14,-16,39,9,2,0])]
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
theorem conclusion : AffineWireTree.Solves t15191 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15191

namespace W113Vega13.C00.N15193
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15193
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15193.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x3e642,0x110101000210,[.raw 2 0x35ddff7 8 0x134020139020004]⟩,⟨2,56602,0x110101000211,[.raw 2 0x35ddff5 8 0x134020004013902]⟩,⟨2,28615,0x110012000110,[.raw 2 0x35f7fd7 29 0x12f020a38053505340f3305320531053014240218061702140a122819]⟩,⟨2,0x187e0,0x1001102111001,[.raw 2 0x1f5f57d 29 0xa38053505340f3305320531053014240218061702140a122819012f02]⟩,⟨2,83117,0x1001010200110,[.raw 2 0x1f77fd7 23 0x132020137013601350133012e012d0224022202000213]⟩,⟨2,54506,0x1001010100120,[.raw 2 0x1f777df 12 0x1320201380224020b020308]⟩,⟨2,85597,0x110101011021,[.raw 2 0x35ddd7d 12 0x1380224020b020308013202]⟩,⟨2,88462,0x1012010000111,[.raw 2 0x1df7fd5 8 0x131020137020304]⟩,⟨2,3901,0x1010012001111,[.raw 2 0x1df7f55 14 0x1330131012f022402030a013702]⟩,⟨2,0x1f66f,0x1000110121100,[.raw 2 0x1fd775f 10 0x1390224040138020b04]⟩,⟨2,9139,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,17421,0x1010010201111,[.raw 2 0x1df7f55 12 0x13102240223020308013702]⟩,⟨2,52760,0x101101210000,[.raw 2 0x375ddff 12 0x13702013102240223020308]⟩,⟨2,6960,0x110101010021,[.raw 2 0x35dddfd 12 0x1380224020b060132020304]⟩,⟨2,4462,0x1010210001111,[.raw 2 0x1df7f55 10 0x1310224020306013702]⟩,⟨2,3015,0x120100111100,[.raw 2 0x37df55f 8 0x135020b04012b02]⟩,⟨2,20945,0x1021011000011,[.raw 2 0x1f75ff5 8 0x12b020135020b04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15193.length) := [(1742,0,0),(3131,0,1),(4231,0,2),(4329,0,3),(3734,0,4),(4222,0,5),(4074,0,6),(4407,0,7),(4607,0,8),(3509,0,9),(3486,0,10),(3788,0,11),(3224,0,12),(0x378a2,0,49),(2005,1,1),(4026,1,2),(3802,1,3),(3807,1,4),(4438,1,5),(4084,1,6),(3598,1,7),(3938,1,8),(3688,1,9),(2977,1,10),(4161,1,11),(4341,1,12),(2066,2,2),(4384,2,3),(4189,2,4),(3402,2,5),(3536,2,6),(3948,2,7),(3244,2,8),(3938,2,9),(4245,2,10),(3581,2,11),(4251,2,12),(2373,3,3),(4137,3,4),(3029,3,5),(3227,3,6),(4714,3,7),(3424,3,8),(3988,3,9),(4485,3,10),(3553,3,11),(4013,3,12),(38831,3,40),(0xa5416,3,49),(0x92b8b,3,55),(0x7fb44,3,56),(1977,4,4),(3892,4,5),(3772,4,6),(4121,4,7),(3873,4,8),(3731,4,9),(3578,4,10),(3992,4,11),(3928,4,12),(1985,5,5),(4113,5,6),(3154,5,7),(3679,5,8),(3992,5,9),(3908,5,10),(4291,5,11),(3925,5,12),(2029,6,6),(3554,6,7),(4029,6,8),(3832,6,9),(3728,6,10),(4335,6,11),(4017,6,12),(2213,7,7),(3564,7,8),(4158,7,9),(4913,7,10),(3255,7,11),(3403,7,12),(1822,8,8),(4292,8,9),(4709,8,10),(3644,8,11),(3557,8,12),(1927,9,9),(3713,9,10),(3896,9,11),(3867,9,12),(2011,10,10),(3402,10,11),(3412,10,12),(0x3c2de,11,11),(3766,11,12),(0x8b722,11,25),(0xf96d9,11,34),(0x4e1ecd,11,36),(70885,11,45),(0x2d790,11,51),(0x4a02f,11,56),(2070,12,12),(0x32cd7,13,47),(0x2510f,17,46),(0x98301,18,34),(0x3a98a,18,46),(0x380ad,19,47),(0x45dab,20,47),(0x9079d,22,34),(0x2da32,23,46),(0x32a50,24,34),(0x68101,24,47),(23237,25,47),(0x3a801,26,34),(0x2ecda,26,46),(86929,27,46),(0x5f942,28,46),(7522,29,40),(83928,29,47),(0x58fcb,29,51),(26677,30,46),(0x9654f,31,34),(0x5df47,31,46),(0x7184f,31,47),(48171,34,38),(0xc544b,34,48),(0x2b156,34,49),(0x72741,34,54),(0x497b3a,34,57),(0x27e9d1,35,49),(0x2a7ee,35,50),(1519,36,40),(17009,36,44),(0x140dd2,36,47),(0x26deec,36,49),(0x36d42b,36,51),(0x30584a,36,53),(0x49973,36,57),(8872,40,49),(11816,40,50),(13614,40,52),(3770,41,47),(98156,44,46),(0x9c459,46,51),(67573,46,54),(0x50d40,46,57),(0x3dc1d,47,49),(0x350af,47,50),(0x16b6e2,47,52),(0xdd4a9,49,49),(30338,49,57),(0x1c8e0b,50,51),(0xa6ec7,51,54),(0x37449,54,56),(0x2e96e,54,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(604,![4,-27,12,30,-1,-14,-14,40,13,-1,18,-15,-16]),(151,![40,5,28,11,30,-18,-17,6,-27,-22,-19,38,27]),(1338,![21,27,-28,-17,11,-6,12,-40,-36,20,21,-2,-2]),(6494,![1,1,3,1,0,-2,-3,-3,3,-3,4,-3,-1]),(1351,![6,13,19,40,19,-23,-23,21,-28,-6,0,0,22]),(46268,![3,0,-1,1,0,-1,-1,-1,0,0,4,-1,-2]),(519,![40,12,0,-12,13,-20,-20,4,-15,-4,11,25,29]),(1139,![32,-10,-36,-29,1,21,21,-9,13,-4,3,25,-40]),(226,![27,-32,25,-4,-12,-12,-12,23,40,-30,26,-29,-8])]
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
theorem conclusion : AffineWireTree.Solves t15193 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15193

namespace W113Vega13.C00.N15194
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15194
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15194.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 23 → CachedRows.Data := ![⟨2,0x10c5b0710f8b497d19310c,0x120101000011,[.raw 2 0x37ddff5 31 0x1390214381436143505332831052f142e01265023041a1418080f0a0b4b1b]⟩,⟨2,0x66c2e0a340d376901213bc,0x110101000021,[.raw 2 0x35ddffd 23 0x139020537053605350a32052f0a2e081a02180a011413]⟩,⟨2,0x54d138fd10dbcaafd12870,0x110201000011,[.raw 2 0x35fdff5 22 0x13902012a01290128012701261421141a461801af11]⟩,⟨2,0x1bce22223f511e4a893a1a,0x110012000111,[.raw 2 0x35f7fd5 31 0x12d0250390f381e370f350a344b332332052f2d2e01270a192a185a03731b]⟩,⟨2,0x186e72f7925ca80cbec50,0x110101011021,[.raw 2 0x35ddd7d 10 0x1390204020306013202]⟩,⟨2,0x2f4e23b10ccd210d81a60,0x110101010021,[.raw 2 0x35dddfd 10 0x1390204040132020304]⟩,⟨2,0x9f3bb1965057b4cb06f4,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013902]⟩,⟨2,0xb2e3eeb3727bb1725d1e2,0x1010012001111,[.raw 2 0x1df7f55 14 0x1330131012f022402030a013702]⟩,⟨2,0x340ca8475e0bc2e18dd716,0x1001010200110,[.raw 2 0x1f77fd7 23 0x1320214390535052c01280a2302210420061a0a031913]⟩,⟨2,0x1228407498141d20ec45cc,0x110101211000,[.raw 2 0x35ddd7f 19 0x13701360135012e02240223020d0132020004]⟩,⟨2,0x78741ed505c17223f12f6,0x1001010101120,[.raw 2 0x1f7775f 10 0x1320203040139020404]⟩,⟨2,0x2c3a50b8990f5a2994232,0x100102110100,[.raw 2 0x37df5df 8 0x12c02012b020304]⟩,⟨2,0x18abe6dce9be4c20a5a892,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x21233c7ba44a910e56f6b4,0x120011000110,[.raw 2 0x37f5fd7 31 0x12f0228391938193505331e31192e01283c22041a101808160e120a03411b]⟩,⟨2,0x23b59a735ed7b7169d57f2,0x1012010000111,[.raw 2 0x1df7fd5 8 0x131020137020304]⟩,⟨2,0x1704683c95376032e3ec6,0x1021010000111,[.raw 2 0x1f77fd5 17 0x13102013701360135012e02240223020d]⟩,⟨2,0x1fa775f502f722bb34db86,0x1001102111000,[.raw 2 0x1f5f57f 31 0x50390f381e370f350a344b332332052f2d2e01270a192a185a03731b012d02]⟩,⟨2,0x2aed9ee9af2ccfbd7d578,0x1001010201110,[.raw 2 0x1f77f57 31 0x132020304323919380f350f3305310f2d2d2c0228322204190a0f1e005019]⟩,⟨2,0xd63b6dc20cc58b2925ff8,0x20100111100,[.raw 2 0x3fdf55f 8 0x13502012b020b04]⟩,⟨2,0x13863229bccb61d7c259a,0x120100111100,[.raw 2 0x37df55f 8 0x135020b04012b02]⟩,⟨2,0x281d52191b1116fbed406,0x110100211100,[.raw 2 0x35dfd5f 14 0x135020b04013901330132020708]⟩,⟨2,0xf5fc5acd333f442089ff2,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13102012c020304]⟩,⟨2,0x310effe193aa7e426d7d4,0x1011012001011,[.raw 2 0x1d77f75 8 0x12b020304012c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15194.length) := [(0x19bcc274f8a04bf68f89120,11,26),(0x10b690eff114adcf87727c,13,13),(0x1a09f6b5453eaff6a3ddfc,13,46),(0x4d5793e072301b14ceaa00,13,49),(0x5ddf04fabe1771f188efbc,13,54),(0x265346cae1eea3d7c45cda,15,45),(0x265346cae1eea3d7c45cda,15,49),(0x1912534fb0eaae5d74483c,15,53),(0x4a8e9926ae69722a6bd9b8,16,51),(0x6bd1f58b373029ca308440,17,34),(0xef14289e8c30ee05e21e38,17,46),(0xe05c69d31b41a10f8da54,18,18),(0x14bc2192572378de3f0f24,18,51),(0x36899388e2fd57d263b9b0,18,54),(0x33e480e2fb96304417294c,18,57),(0x3be1f3727abd736cc6dca2,19,46),(0x38df01e7387a132ac68bbc,19,51),(0x45132b1fa5e038f46b6ac4,20,47),(0x90def10cf6097c16480b2,22,54),(0xd40f37b3103f57a50149e,23,46),(0x116d1a42bf2287b0c5c304,24,24),(0x500ecd1a91eb32dc0c892,24,38),(0x651da35da0a94c2931a6c,24,40),(0xe7997d6c73bd8e8722a56c,24,47),(0x2dcdf55931077c8e1bd5e,24,53),(0x5717c2ce86dec95925fdd6,25,56),(0x1d2af03bd058d77e5726c60,26,35),(0x2177cf38d695916679f7c,26,45),(0x5983bdd01ce471e234ee8a,26,46),(0x606e11dfaf411c78a4c4a6,26,49),(0x2971e8aebfdba3615db42a,26,54),(0x293475e24b74ea636ea0a,27,40),(0x17b24d83f11633c461ecd0,27,46),(0x3bc7e0604adb0693ed5f9a,27,47),(0xad4fab5d7017165cf6ad56,27,57),(0x68080b9076b3e521cf55b6,29,57),(0xa4b667c33cd81023ade228,31,46),(0x475afd16596562236dd784,31,49),(0x59bcffea83776988b93960,31,53),(0x1b64e0e45ec0caa5d98ba5c,33,34),(0x986d0e1d1ab89e4dee2588,33,35),(0x405edae5fc360d6039e11c,33,45),(0x6685ff059b0781667115c6,33,46),(0x130bc135f312563d090d86a,33,47),(0x1cbc062bb98d67766cef24,34,38),(0xbfaa40f85b85fc377f5a4,34,39),(0x16f7527915b2da63a71806,34,42),(0x2e076e013406a0d924b90,38,47),(0x2a593ea408f4e3809999f,38,57),(0x5977bb3f13414a9d5a0cf,39,46),(0x6a08ab83e49e4aecda366,39,50),(0xcf3d6381dcec2f2f608f,40,40),(0x183d7658a42a811ab687b,40,45),(0xa9687ddf98637a8a5c59c,40,47),(0x60ed58701ac1704a610b9,40,51),(0x18fd3a042768f9179773ff,40,53),(0xca5a1d88d610a57a04e3,40,56),(0x112642d7485973a100355e,40,57),(0x4f5aa104f1e0edb6d9014,41,46),(0x133cbb4a96f2cb4c2b862,41,47),(0x117ee037bb920368a9af86,42,47),(0x54890320fcf72144fc615,42,57),(0x8791bbad7c29da66433500,45,45),(0x4b75c9f2aee6a4c8a1cf86,49,49),(0x59aba6d20ce72c10783873,50,55),(0x1cb78905d648bbcf6d940,51,54),(0x7a96c9ff0dbbe33b2f6602,53,53),(0x265276ec1de7de5f834e55,54,54),(0xa0ad5d59ee4045acca413c,55,55)]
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
theorem conclusion : AffineWireTree.Solves t15194 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15194

namespace W113Vega13.C00.N15195
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15195
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15195.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x3fc30,0x1001020111001,[.raw 2 0x1f7f57d 28 0x1340208812f0b2a03290b2707b6241e216e1f01be1d01dc180a9413]⟩,⟨2,0x38219,0x1001010200110,[.raw 2 0x1f77fd7 19 0x132020534052e052d1e2414230221081c190f]⟩,⟨2,0x1dee8,0x110121000110,[.raw 2 0x35ddfd7 28 0x8812f0b2a03290b2707b6241e216e1f01be1d01dc180a9413013402]⟩,⟨2,0x2fb48,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13102012c020304]⟩,⟨2,24138,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,32199,0x110112000110,[.raw 2 0x35d7fd7 28 0x8812f0b2a03290b2707b6241e216e1f01be1d01dc180a9413013302]⟩,⟨2,78735,0x2001010100110,[.raw 2 0x3f777d7 8 0x13202012e020004]⟩,⟨2,55847,0x1001102111001,[.raw 2 0x1f5f57d 19 0xa330a24011d011b0118011401120a0f012f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15195.length) := [(3298,0,0),(6558,0,1),(6815,0,2),(6290,0,3),(6560,0,4),(5694,0,5),(5607,0,6),(5538,0,7),(5451,0,8),(5588,0,9),(6090,0,10),(6194,0,11),(6585,0,12),(3217,1,1),(6948,1,2),(6655,1,3),(6524,1,4),(5917,1,5),(5665,1,6),(5661,1,7),(5599,1,8),(5314,1,9),(5924,1,10),(6192,1,11),(6638,1,12),(3567,2,2),(6455,2,3),(7231,2,4),(5270,2,5),(5423,2,6),(5185,2,7),(4999,2,8),(5695,2,9),(5948,2,10),(6435,2,11),(6889,2,12),(3361,3,3),(6242,3,4),(5695,3,5),(5722,3,6),(5788,3,7),(5747,3,8),(5875,3,9),(6059,3,10),(0x86d18,3,11),(6344,3,12),(0x5c60f7,3,36),(0x6981c1,3,46),(0x7f701c,3,50),(0x23099a,3,52),(3582,4,4),(5767,4,5),(5533,4,6),(5436,4,7),(5372,4,8),(5280,4,9),(5698,4,10),(6335,4,11),(6703,4,12),(3016,5,5),(6380,5,6),(6297,5,7),(6361,5,8),(6848,5,9),(6223,5,10),(6004,5,11),(5637,5,12),(3221,6,6),(6528,6,7),(6572,6,8),(6496,6,9),(6103,6,10),(5914,6,11),(5587,6,12),(3307,7,7),(6638,7,8),(6710,7,9),(6211,7,10),(5914,7,11),(5490,7,12),(3324,8,8),(6820,8,9),(6213,8,10),(5793,8,11),(5367,8,12),(2913,9,9),(6020,9,10),(5807,9,11),(5607,9,12),(0xbeb3f,9,34),(0x192a3e,9,36),(3111,10,10),(5997,10,11),(6026,10,12),(3043,11,11),(6225,11,12),(0x7bae5,11,24),(54847,11,26),(0x18f320,11,36),(0x24aac2,11,49),(0x1010b0,11,50),(0x13cd77,11,51),(0x2ff26,11,52),(3297,12,12),(0x32f63,14,29),(0x2fc3f,14,50),(0xa1f70,16,47),(0x14fd26,17,36),(0x35b86,17,47),(60407,17,50),(0x26159,17,52),(0x2c68d,18,29),(10727,18,40),(12635,18,44),(0x567d0,18,46),(0x2864d,18,47),(0x8ef78,18,50),(77831,22,29),(17233,22,47),(75969,23,46),(0xc2b4a,24,34),(0x106e29,24,35),(0x115e0c,24,36),(0x223fb,24,43),(0x20763,25,46),(0x49262,26,46),(41105,26,47),(0x6608b,26,50),(0x326a0,26,52),(60627,27,47),(0x490f0,28,34),(0x5c51e,28,46),(0x1a082,28,47),(0x2ab82,29,34),(86124,29,35),(0x2807f,29,43),(26234,29,46),(0x20fec,29,49),(0xa6834,29,50),(0x72924,29,52),(63995,30,46),(0x19ad4,31,46),(0xcdd24,32,34),(0x1b8e6,32,52),(0x2d1b1,33,52),(0x7e60a,34,44),(0xc4ace,34,46),(0x99f9d,34,51),(0xf454e,35,47),(0x1e31c7,35,52),(28103,36,39),(0x54009,36,48),(0x473bfe,36,49),(17246,39,47),(9661,40,43),(7044,40,49),(29333,42,47),(0x6d2c3,43,44),(0xd7623,43,49),(0x161214,44,46),(0x9b813,46,50),(0xa08ac,46,51),(0xfdad6,47,48),(0x4ff69,49,49),(0x249ce5,49,52),(0x216031,50,50),(0xd5ba4,50,51),(0x8f242,52,52)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(659,![13,13,31,-5,40,-13,-13,-20,-25,-15,-11,11,17]),(29,![33,-34,16,-37,-26,31,-7,-8,9,-40,20,5,21]),(514,![29,34,40,35,14,-21,-27,-25,-29,-27,4,4,29]),(1486,![7,-22,18,-1,-17,28,-1,7,14,-40,-1,-3,7]),(948,![19,12,3,-25,-25,-8,-16,-9,36,15,3,40,19])]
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
theorem conclusion : AffineWireTree.Solves t15195 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15195

namespace W113Vega13.C00
open QuadraticCertificate FlatCases
theorem solve15195 : AffineWireTree.Solves t15195 goal := N15195.conclusion
theorem solve15194 : AffineWireTree.Solves t15194 goal := N15194.conclusion
theorem solve15193 : AffineWireTree.Solves t15193 goal := N15193.conclusion
theorem solve15192 : AffineWireTree.Solves t15192 goal := AffineWireTree.combine t15192 l15192 goal solve15193 solve15194
theorem solve15191 : AffineWireTree.Solves t15191 goal := N15191.conclusion
theorem solve15190 : AffineWireTree.Solves t15190 goal := N15190.conclusion
theorem solve15189 : AffineWireTree.Solves t15189 goal := AffineWireTree.combine t15189 l15189 goal solve15190 solve15191
theorem solve15188 : AffineWireTree.Solves t15188 goal := N15188.conclusion
theorem solve15187 : AffineWireTree.Solves t15187 goal := N15187.conclusion
theorem solve15186 : AffineWireTree.Solves t15186 goal := AffineWireTree.combine t15186 l15186 goal solve15187 solve15188
theorem solve15185 : AffineWireTree.Solves t15185 goal := AffineWireTree.combine t15185 l15185 goal solve15186 solve15189
theorem solve15184 : AffineWireTree.Solves t15184 goal := AffineWireTree.combine t15184 l15184 goal solve15185 solve15192
theorem solve15183 : AffineWireTree.Solves t15183 goal := N15183.conclusion
theorem solve15182 : AffineWireTree.Solves t15182 goal := N15182.conclusion
theorem solve15181 : AffineWireTree.Solves t15181 goal := AffineWireTree.combine t15181 l15181 goal solve15182 solve15183
theorem solve15180 : AffineWireTree.Solves t15180 goal := AffineWireTree.combine t15180 l15180 goal solve15181 solve15184
theorem solve15179 : AffineWireTree.Solves t15179 goal := N15179.conclusion
theorem solve15178 : AffineWireTree.Solves t15178 goal := N15178.conclusion
theorem solve15177 : AffineWireTree.Solves t15177 goal := AffineWireTree.combine t15177 l15177 goal solve15178 solve15179
theorem solve15176 : AffineWireTree.Solves t15176 goal := N15176.conclusion
theorem solve15175 : AffineWireTree.Solves t15175 goal := N15175.conclusion
theorem solve15174 : AffineWireTree.Solves t15174 goal := AffineWireTree.combine t15174 l15174 goal solve15175 solve15176
theorem solve15173 : AffineWireTree.Solves t15173 goal := N15173.conclusion
theorem solve15172 : AffineWireTree.Solves t15172 goal := AffineWireTree.combine t15172 l15172 goal solve15173 solve15174
theorem solve15171 : AffineWireTree.Solves t15171 goal := AffineWireTree.combine t15171 l15171 goal solve15172 solve15177
theorem solve15170 : AffineWireTree.Solves t15170 goal := N15170.conclusion
theorem solve15169 : AffineWireTree.Solves t15169 goal := AffineWireTree.combine t15169 l15169 goal solve15170 solve15171
theorem solve15168 : AffineWireTree.Solves t15168 goal := N15168.conclusion
theorem solve15167 : AffineWireTree.Solves t15167 goal := N15167.conclusion
theorem solve15166 : AffineWireTree.Solves t15166 goal := AffineWireTree.combine t15166 l15166 goal solve15167 solve15168
theorem solve15165 : AffineWireTree.Solves t15165 goal := N15165.conclusion
theorem solve15164 : AffineWireTree.Solves t15164 goal := AffineWireTree.combine t15164 l15164 goal solve15165 solve15166
theorem solve15163 : AffineWireTree.Solves t15163 goal := N15163.conclusion
theorem solve15162 : AffineWireTree.Solves t15162 goal := AffineWireTree.combine t15162 l15162 goal solve15163 solve15164
theorem solve15161 : AffineWireTree.Solves t15161 goal := AffineWireTree.combine t15161 l15161 goal solve15162 solve15169
theorem solve15160 : AffineWireTree.Solves t15160 goal := AffineWireTree.combine t15160 l15160 goal solve15161 solve15180
theorem solve15159 : AffineWireTree.Solves t15159 goal := N15159.conclusion
theorem solve15158 : AffineWireTree.Solves t15158 goal := N15158.conclusion
theorem solve15157 : AffineWireTree.Solves t15157 goal := AffineWireTree.combine t15157 l15157 goal solve15158 solve15159
theorem solve15156 : AffineWireTree.Solves t15156 goal := N15156.conclusion
theorem solve15155 : AffineWireTree.Solves t15155 goal := AffineWireTree.combine t15155 l15155 goal solve15156 solve15157
theorem solve15154 : AffineWireTree.Solves t15154 goal := N15154.conclusion
theorem solve15153 : AffineWireTree.Solves t15153 goal := N15153.conclusion
theorem solve15152 : AffineWireTree.Solves t15152 goal := AffineWireTree.combine t15152 l15152 goal solve15153 solve15154
theorem solve15151 : AffineWireTree.Solves t15151 goal := N15151.conclusion
theorem solve15150 : AffineWireTree.Solves t15150 goal := AffineWireTree.combine t15150 l15150 goal solve15151 solve15152
theorem solve15149 : AffineWireTree.Solves t15149 goal := AffineWireTree.combine t15149 l15149 goal solve15150 solve15155
theorem solve15148 : AffineWireTree.Solves t15148 goal := N15148.conclusion
theorem solve15147 : AffineWireTree.Solves t15147 goal := N15147.conclusion
theorem solve15146 : AffineWireTree.Solves t15146 goal := AffineWireTree.combine t15146 l15146 goal solve15147 solve15148
theorem solve15145 : AffineWireTree.Solves t15145 goal := N15145.conclusion
theorem solve15144 : AffineWireTree.Solves t15144 goal := N15144.conclusion
theorem solve15143 : AffineWireTree.Solves t15143 goal := AffineWireTree.combine t15143 l15143 goal solve15144 solve15145
theorem solve15142 : AffineWireTree.Solves t15142 goal := AffineWireTree.combine t15142 l15142 goal solve15143 solve15146
theorem solve15141 : AffineWireTree.Solves t15141 goal := N15141.conclusion
theorem solve15140 : AffineWireTree.Solves t15140 goal := AffineWireTree.combine t15140 l15140 goal solve15141 solve15142
theorem solve15139 : AffineWireTree.Solves t15139 goal := AffineWireTree.combine t15139 l15139 goal solve15140 solve15149
theorem solve15138 : AffineWireTree.Solves t15138 goal := N15138.conclusion
theorem solve15137 : AffineWireTree.Solves t15137 goal := N15137.conclusion
theorem solve15136 : AffineWireTree.Solves t15136 goal := AffineWireTree.combine t15136 l15136 goal solve15137 solve15138
theorem solve15135 : AffineWireTree.Solves t15135 goal := N15135.conclusion
theorem solve15134 : AffineWireTree.Solves t15134 goal := AffineWireTree.combine t15134 l15134 goal solve15135 solve15136
theorem solve15133 : AffineWireTree.Solves t15133 goal := AffineWireTree.combine t15133 l15133 goal solve15134 solve15139
theorem solve15132 : AffineWireTree.Solves t15132 goal := AffineWireTree.combine t15132 l15132 goal solve15133 solve15160
theorem solve15131 : AffineWireTree.Solves t15131 goal := AffineWireTree.combine t15131 l15131 goal solve15132 solve15195
theorem solve15130 : AffineWireTree.Solves t15130 goal := N15130.conclusion
theorem solve15129 : AffineWireTree.Solves t15129 goal := N15129.conclusion
theorem solve15128 : AffineWireTree.Solves t15128 goal := N15128.conclusion
theorem solve15127 : AffineWireTree.Solves t15127 goal := N15127.conclusion
theorem solve15126 : AffineWireTree.Solves t15126 goal := AffineWireTree.combine t15126 l15126 goal solve15127 solve15128
theorem solve15125 : AffineWireTree.Solves t15125 goal := N15125.conclusion
theorem solve15124 : AffineWireTree.Solves t15124 goal := AffineWireTree.combine t15124 l15124 goal solve15125 solve15126
theorem solve15123 : AffineWireTree.Solves t15123 goal := AffineWireTree.combine t15123 l15123 goal solve15124 solve15129
theorem solve15122 : AffineWireTree.Solves t15122 goal := N15122.conclusion
theorem solve15121 : AffineWireTree.Solves t15121 goal := AffineWireTree.combine t15121 l15121 goal solve15122 solve15123
theorem solve15120 : AffineWireTree.Solves t15120 goal := N15120.conclusion
theorem solve15119 : AffineWireTree.Solves t15119 goal := AffineWireTree.combine t15119 l15119 goal solve15120 solve15121
theorem solve15118 : AffineWireTree.Solves t15118 goal := AffineWireTree.combine t15118 l15118 goal solve15119 solve15130
theorem solve15117 : AffineWireTree.Solves t15117 goal := N15117.conclusion
theorem solve15116 : AffineWireTree.Solves t15116 goal := N15116.conclusion
theorem solve15115 : AffineWireTree.Solves t15115 goal := AffineWireTree.combine t15115 l15115 goal solve15116 solve15117
theorem solve15114 : AffineWireTree.Solves t15114 goal := N15114.conclusion
theorem solve15113 : AffineWireTree.Solves t15113 goal := N15113.conclusion
theorem solve15112 : AffineWireTree.Solves t15112 goal := AffineWireTree.combine t15112 l15112 goal solve15113 solve15114
theorem solve15111 : AffineWireTree.Solves t15111 goal := N15111.conclusion
theorem solve15110 : AffineWireTree.Solves t15110 goal := AffineWireTree.combine t15110 l15110 goal solve15111 solve15112
theorem solve15109 : AffineWireTree.Solves t15109 goal := AffineWireTree.combine t15109 l15109 goal solve15110 solve15115
theorem solve15108 : AffineWireTree.Solves t15108 goal := AffineWireTree.combine t15108 l15108 goal solve15109 solve15118
theorem solve15107 : AffineWireTree.Solves t15107 goal := N15107.conclusion
theorem solve15106 : AffineWireTree.Solves t15106 goal := N15106.conclusion
theorem solve15105 : AffineWireTree.Solves t15105 goal := N15105.conclusion
theorem solve15104 : AffineWireTree.Solves t15104 goal := AffineWireTree.combine t15104 l15104 goal solve15105 solve15106
theorem solve15103 : AffineWireTree.Solves t15103 goal := N15103.conclusion
theorem solve15102 : AffineWireTree.Solves t15102 goal := N15102.conclusion
theorem solve15101 : AffineWireTree.Solves t15101 goal := AffineWireTree.combine t15101 l15101 goal solve15102 solve15103
theorem solve15100 : AffineWireTree.Solves t15100 goal := AffineWireTree.combine t15100 l15100 goal solve15101 solve15104
theorem solve15099 : AffineWireTree.Solves t15099 goal := AffineWireTree.combine t15099 l15099 goal solve15100 solve15107
theorem solve15098 : AffineWireTree.Solves t15098 goal := AffineWireTree.combine t15098 l15098 goal solve15099 solve15108
theorem solve15097 : AffineWireTree.Solves t15097 goal := AffineWireTree.combine t15097 l15097 goal solve15098 solve15131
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

theorem solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1.H2 := by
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
    have v11714 : Valid t11714 x := by
      refine push_valid 38 t8832 ⟨negLinear l8832, true⟩ x v8832 ?_
      change 0 < evalLinear (negLinear l8832) x
      rw [evalLinear_neg, e8832]
      exact neg_pos.mpr (hneg 5771 (by decide))
    have e11714 : evalLinear l11714 x = signedMass w 4920 := eval_mask w 4920 l11714 (by decide +kernel)
    have v12104 : Valid t12104 x := by
      refine push_valid 38 t11714 ⟨negLinear l11714, true⟩ x v11714 ?_
      change 0 < evalLinear (negLinear l11714) x
      rw [evalLinear_neg, e11714]
      exact neg_pos.mpr (hneg 4920 (by decide))
    have e12104 : evalLinear l12104 x = signedMass w 7512 := eval_mask w 7512 l12104 (by decide +kernel)
    have v12105 : Valid t12105 x := by
      refine push_valid 38 t12104 ⟨l12104, false⟩ x v12104 ?_
      change 0 ≤ evalLinear l12104 x
      rw [e12104]
      exact hpos 7512 (by decide)
    have e12105 : evalLinear l12105 x = signedMass w 4921 := eval_mask w 4921 l12105 (by decide +kernel)
    have v14847 : Valid t14847 x := by
      refine push_valid 38 t12105 ⟨negLinear l12105, true⟩ x v12105 ?_
      change 0 < evalLinear (negLinear l12105) x
      rw [evalLinear_neg, e12105]
      exact neg_pos.mpr (hneg 4921 (by decide))
    have e14847 : evalLinear l14847 x = signedMass w 3407 := eval_mask w 3407 l14847 (by decide +kernel)
    have v14848 : Valid t14848 x := by
      refine push_valid 38 t14847 ⟨l14847, false⟩ x v14847 ?_
      change 0 ≤ evalLinear l14847 x
      rw [e14847]
      exact hpos 3407 (by decide)
    have e14848 : evalLinear l14848 x = signedMass w 5767 := eval_mask w 5767 l14848 (by decide +kernel)
    have v14849 : Valid t14849 x := by
      refine push_valid 38 t14848 ⟨l14848, false⟩ x v14848 ?_
      change 0 ≤ evalLinear l14848 x
      rw [e14848]
      exact hpos 5767 (by decide)
    have e14849 : evalLinear l14849 x = signedMass w 3417 := eval_mask w 3417 l14849 (by decide +kernel)
    have v15097 : Valid t15097 x := by
      refine push_valid 38 t14849 ⟨negLinear l14849, true⟩ x v14849 ?_
      change 0 < evalLinear (negLinear l14849) x
      rw [evalLinear_neg, e14849]
      exact neg_pos.mpr (hneg 3417 (by decide))
    exact solve15097 x (fun j => hw.nonneg _) (weights_mass w hw) v15097
  obtain ⟨s, h0, hm, he⟩ := hs
  refine ⟨s, h0, hm, ?_⟩
  rw [quadratic_eq_classical] at he
  exact he
end W113Vega13.PhysicalCase

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1.H2 := W113Vega13.PhysicalCase.solution
