import OMAReductions.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1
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
def t1214 := AffineClosure.positive t1213 l1213
def l1214 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,1]
def t1215 := AffineClosure.positive t1214 l1214
def l1215 : Linear 13 := ![1,1,1,-1,-1,-1,1,1,-1,-1,1,1,-1]
def t1216 := AffineClosure.positive t1215 l1215
def l1216 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,-1,1]
def t1217 := AffineClosure.positive t1216 l1216
def l1217 : Linear 13 := ![-1,-1,-1,1,1,1,-1,-1,1,1,-1,1,1]
def t1327 := AffineClosure.negative t1217 l1217
def l1327 : Linear 13 := ![-1,-1,1,-1,1,1,-1,-1,1,-1,-1,-1,1]
def t1328 := AffineClosure.positive t1327 l1327
def l1328 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,1,1,-1,-1,1]
def t1329 := AffineClosure.positive t1328 l1328
def l1329 : Linear 13 := ![-1,-1,-1,1,1,1,-1,1,1,1,-1,-1,1]
def t1330 := AffineClosure.positive t1329 l1329
def l1330 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,1,-1,-1,1]
def t1331 := AffineClosure.positive t1330 l1330
def l1331 : Linear 13 := ![1,-1,-1,-1,1,-1,1,1,-1,1,-1,1,1]
def t1332 := AffineClosure.positive t1331 l1331
def l1332 : Linear 13 := ![-1,-1,-1,-1,1,1,1,-1,1,1,-1,-1,-1]
def t1333 := AffineClosure.positive t1332 l1332
def t1334 := AffineClosure.negative t1332 l1332
def l1334 : Linear 13 := ![1,1,-1,-1,1,-1,1,1,-1,1,-1,-1,1]
def t1335 := AffineClosure.positive t1334 l1334
def l1335 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,-1,1]
def t1336 := AffineClosure.positive t1335 l1335
def l1336 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,1]
def t1337 := AffineClosure.positive t1336 l1336
def t1338 := AffineClosure.negative t1336 l1336
def t1339 := AffineClosure.negative t1335 l1335
def t1340 := AffineClosure.negative t1334 l1334
def t1341 := AffineClosure.negative t1331 l1331
def t1342 := AffineClosure.negative t1330 l1330
def l1342 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,-1,-1,1]
def t1343 := AffineClosure.positive t1342 l1342
def t1344 := AffineClosure.negative t1342 l1342
def l1344 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,-1,1]
def t1345 := AffineClosure.positive t1344 l1344
def l1345 : Linear 13 := ![-1,1,-1,1,1,1,-1,-1,1,1,-1,1,1]
def t1346 := AffineClosure.positive t1345 l1345
def l1346 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,1,-1,-1,-1]
def t1347 := AffineClosure.positive t1346 l1346
def l1347 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t1348 := AffineClosure.positive t1347 l1347
def l1348 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,-1]
def t1349 := AffineClosure.positive t1348 l1348
def l1349 : Linear 13 := ![-1,1,1,1,-1,1,-1,1,1,-1,-1,-1,-1]
def t1350 := AffineClosure.positive t1349 l1349
def t1351 := AffineClosure.negative t1349 l1349
def t1352 := AffineClosure.negative t1348 l1348
def t1353 := AffineClosure.negative t1347 l1347
def t1354 := AffineClosure.negative t1346 l1346
def l1354 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,1,-1,1,1,-1]
def t1355 := AffineClosure.positive t1354 l1354
def t1356 := AffineClosure.negative t1354 l1354
def t1357 := AffineClosure.negative t1345 l1345
def l1357 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,1,1,-1,1,-1]
def t1358 := AffineClosure.positive t1357 l1357
def l1358 : Linear 13 := ![1,-1,-1,-1,1,-1,1,1,-1,1,-1,1,1]
def t1359 := AffineClosure.positive t1358 l1358
def l1359 : Linear 13 := ![-1,-1,1,-1,-1,1,-1,1,1,-1,-1,1,1]
def t1360 := AffineClosure.positive t1359 l1359
def l1360 : Linear 13 := ![-1,1,1,1,-1,1,-1,1,1,-1,-1,-1,1]
def t1361 := AffineClosure.positive t1360 l1360
def t1362 := AffineClosure.negative t1360 l1360
def t1363 := AffineClosure.negative t1359 l1359
def l1363 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,-1,-1]
def t1364 := AffineClosure.positive t1363 l1363
def t1365 := AffineClosure.negative t1363 l1363
def l1365 : Linear 13 := ![-1,-1,1,1,-1,-1,1,1,1,-1,1,1,-1]
def t1366 := AffineClosure.positive t1365 l1365
def t1367 := AffineClosure.negative t1365 l1365
def t1368 := AffineClosure.negative t1358 l1358
def t1369 := AffineClosure.negative t1357 l1357
def t1370 := AffineClosure.negative t1344 l1344
def l1370 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,1,-1,1,1]
def t1371 := AffineClosure.positive t1370 l1370
def l1371 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,-1,-1]
def t1372 := AffineClosure.positive t1371 l1371
def t1373 := AffineClosure.negative t1371 l1371
def l1373 : Linear 13 := ![-1,-1,-1,-1,1,1,1,-1,1,1,-1,-1,-1]
def t1374 := AffineClosure.positive t1373 l1373
def t1375 := AffineClosure.negative t1373 l1373
def l1375 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,1,-1,1,1,-1]
def t1376 := AffineClosure.positive t1375 l1375
def t1377 := AffineClosure.negative t1375 l1375
def l1377 : Linear 13 := ![-1,1,1,-1,-1,1,-1,1,1,-1,-1,-1,1]
def t1378 := AffineClosure.positive t1377 l1377
def t1379 := AffineClosure.negative t1377 l1377
def t1380 := AffineClosure.negative t1370 l1370
def l1380 : Linear 13 := ![-1,-1,-1,-1,1,1,1,-1,1,1,-1,-1,-1]
def t1381 := AffineClosure.positive t1380 l1380
def t1382 := AffineClosure.negative t1380 l1380
def t1383 := AffineClosure.negative t1329 l1329
def l1383 : Linear 13 := ![-1,-1,1,-1,-1,1,-1,1,1,-1,1,-1,-1]
def t1384 := AffineClosure.positive t1383 l1383
def l1384 : Linear 13 := ![1,1,-1,1,1,-1,1,1,-1,1,-1,1,1]
def t1385 := AffineClosure.positive t1384 l1384
def l1385 : Linear 13 := ![-1,1,1,1,-1,-1,1,-1,1,-1,1,1,-1]
def t1386 := AffineClosure.positive t1385 l1385
def t1387 := AffineClosure.negative t1385 l1385
def t1388 := AffineClosure.negative t1384 l1384
def t1389 := AffineClosure.negative t1383 l1383
def l1389 : Linear 13 := ![-1,1,1,-1,-1,1,-1,1,-1,-1,1,-1,1]
def t1390 := AffineClosure.positive t1389 l1389
def l1390 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,1]
def t1391 := AffineClosure.positive t1390 l1390
def l1391 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t1392 := AffineClosure.positive t1391 l1391
def t1393 := AffineClosure.negative t1391 l1391
def t1394 := AffineClosure.negative t1390 l1390
def t1395 := AffineClosure.negative t1389 l1389
def l1395 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,1,-1,1,-1]
def t1396 := AffineClosure.positive t1395 l1395
def l1396 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,1]
def t1397 := AffineClosure.positive t1396 l1396
def t1398 := AffineClosure.negative t1396 l1396
def t1399 := AffineClosure.negative t1395 l1395
def l1399 : Linear 13 := ![-1,1,-1,-1,1,-1,1,-1,1,1,1,1,-1]
def t1400 := AffineClosure.positive t1399 l1399
def l1400 : Linear 13 := ![1,1,-1,-1,-1,-1,1,1,-1,1,1,1,1]
def t1401 := AffineClosure.positive t1400 l1400
def l1401 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,1,-1,1,1,-1]
def t1402 := AffineClosure.positive t1401 l1401
def t1403 := AffineClosure.negative t1401 l1401
def t1404 := AffineClosure.negative t1400 l1400
def t1405 := AffineClosure.negative t1399 l1399
def t1406 := AffineClosure.negative t1328 l1328
def l1406 : Linear 13 := ![-1,-1,-1,1,1,1,1,-1,1,1,-1,-1,1]
def t1407 := AffineClosure.positive t1406 l1406
def l1407 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,1,-1,1,1,1]
def t1408 := AffineClosure.positive t1407 l1407
def l1408 : Linear 13 := ![1,-1,-1,1,1,-1,1,1,1,-1,-1,1,-1]
def t1409 := AffineClosure.positive t1408 l1408
def l1409 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,1,-1,1,1,-1]
def t1410 := AffineClosure.positive t1409 l1409
def t1411 := AffineClosure.negative t1409 l1409
def t1412 := AffineClosure.negative t1408 l1408
def l1412 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t1413 := AffineClosure.positive t1412 l1412
def l1413 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,-1,-1,1]
def t1414 := AffineClosure.positive t1413 l1413
def t1415 := AffineClosure.negative t1413 l1413
def t1416 := AffineClosure.negative t1412 l1412
def l1416 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,-1,1,1,-1]
def t1417 := AffineClosure.positive t1416 l1416
def t1418 := AffineClosure.negative t1416 l1416
def l1418 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,-1,1,1,1,1]
def t1419 := AffineClosure.positive t1418 l1418
def t1420 := AffineClosure.negative t1418 l1418
def t1421 := AffineClosure.negative t1407 l1407
def l1421 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t1422 := AffineClosure.positive t1421 l1421
def t1423 := AffineClosure.negative t1421 l1421
def l1423 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,1,1,-1,1,-1]
def t1424 := AffineClosure.positive t1423 l1423
def t1425 := AffineClosure.negative t1423 l1423
def t1426 := AffineClosure.negative t1406 l1406
def l1426 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,1,-1,1,1,-1]
def t1427 := AffineClosure.positive t1426 l1426
def t1428 := AffineClosure.negative t1426 l1426
def l1428 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,-1,-1]
def t1429 := AffineClosure.positive t1428 l1428
def t1430 := AffineClosure.negative t1428 l1428
end W113Vega13.C08

namespace W113Vega13.C08.N1333
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1333
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1333.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 22 → CachedRows.Data := ![⟨2,0x2aa85ad9d27ae9503942,0x1001102110000,[.raw 2 0x1f5f5ff 10 0x138020c040130020304]⟩,⟨2,0x1efdcdecd05bd93f2190,0x1001100110200,[.raw 2 0x1f5f5ff 12 0x133012f012c060130020304]⟩,⟨2,0x4b0c91055f21de3b9d66,0x1102110000,[.raw 2 0x3f5f5ff 10 0x138020130020c020306]⟩,⟨2,0xda82bfa9b934518a8076,0x1000100111200,[.raw 2 0x1fdf57f 10 0x131020130012f012c06]⟩,⟨2,0x23edd651a63360e26f9e,0x1000100110200,[.raw 2 0x1fdf5ff 12 0x133020130012f012c020308]⟩,⟨2,0x92b6eecb9abeb761a584,0x1101211000,[.raw 2 0x3f5dd7f 33 0x138020304492b242a02290dd62314200a1e141a0a160a1205da1002fc0e0ea117]⟩,⟨2,0x4c33a0e47f1636d203cc,0x2101111000,[.raw 2 0x3fdd57f 10 0x138020304012f020b04]⟩,⟨2,0x198831ffa4063ee33f62,0x100100111200,[.raw 2 0x37df57f 25 0x12e020538053632343732052f052d02261416180e0a037315]⟩,⟨2,0xe9bc1b251755723d42ce,0x100100121100,[.raw 2 0x37df75f 37 0x12e0201c8387d364b3401c83201c82d082b03261e211e171e165014028e0d01fa0305a31b]⟩,⟨2,0x166b6bfbccb8a92bec52,0x10210101110,[.raw 2 0x3df7757 8 0x127020136020b04]⟩,⟨2,0x3e2d1b7248ae16a1918,0x1110010200111,[.raw 2 0x15f7fd5 33 0x492b242a02290dd62314200a1e141a0a160a1205da1002fc0e0ea1170138020304]⟩,⟨2,0x1d7024ae0250896efb2c,0x1112010000111,[.raw 2 0x15f7fd5 10 0x12f020b040138020304]⟩,⟨2,0x7ea8f60f542b0f5cc5e0,0x1110210001111,[.raw 2 0x15f7f55 29 0x5371436192f052e012b0a1f021d02121610020e140b32033219013802]⟩,⟨2,0x343a57f84e13603acbd8,0x10110201110,[.raw 2 0x3dd7f57 10 0x1270201360223020b06]⟩,⟨2,0x8e8283d2470beb2595e,0x1110010021111,[.raw 2 0x15f7f55 27 0xa370a2f0f2e0f2d012b062102180810040e080d28032317013802]⟩,⟨2,0x54c75ffd028287558cac,0x110110201110,[.raw 2 0x35d7f57 10 0x127020b040136022304]⟩,⟨2,0x280fd608d8681786560a,0x1101001210001,[.raw 2 0x177ddfd 10 0x1360223020b06012702]⟩,⟨2,0x1a38f777adc4e75de7d0,0x111011000211,[.raw 2 0x3575ff5 10 0x130012f012c06013102]⟩,⟨2,0x4013bc85c6aada4aed2c,0x1101021010001,[.raw 2 0x177ddfd 6 0x13702012702]⟩,⟨2,0x37fec2ff97acafb1c30c,0x1101201010001,[.raw 2 0x177ddfd 8 0x136020b04012702]⟩,⟨2,0xb211c0bf051bb914b626,0x2101101010001,[.raw 2 0x375ddfd 8 0x136020b04012d02]⟩,⟨2,0x567c065831c85b2d1dc,0x2010010101110,[.raw 2 0x3df7757 8 0x12d020136020b04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1333.length) := [(0x7ffc717e6ba04a0b0e60,3,13),(0x7cc9f01c0fd7f75c9a04,3,18),(0x9341da8c8c8d57c77326,3,38),(0x53d0aef9472a604679ba,3,40),(0x3d5c55ee4f121eac929a,3,41),(0x1cbfba2ad0168bfa2d90,13,13),(0x6926b6e12346ab4d294c,13,16),(0x91491f67564bdddf560c,13,29),(0xbc0fa0b41a472ae582e,13,43),(0x140fd411809bf1ad72adc,13,52),(0x606ade5ea271322c3258,13,53),(0x8b61a565db411cb26e6c,16,16),(0x946804acda333f4629a4,16,29),(0x3b4f50fc591dd82553c4,16,39),(0x32e35ba1af2427512a44,16,43),(0xf00502ea675eda465586,16,45),(0x42119c2b30148b874f5c,16,46),(0xa67d215b11d1d3ab96c0,16,50),(0x8904985dce483d6f43a2,16,53),(0x125c58e6ca3ce3d5acf58,17,46),(0x783fb892490420b5b740,17,54),(0x1f8f766222dc8b2498ea,18,43),(0x2343dcd6c3f0b0d156364,18,55),(0x19117a06bbf02f5b18d58,19,46),(0xe17d5984863f95a413aa,20,45),(0xe858c05ba446ea772580,20,56),(0x1dcd482c797b7453c7904,22,35),(0x2d2197b011a87043a81c,22,47),(0xbedba7647d40235b941a,23,56),(0x87b2fb6dc5c35f2342b8,24,36),(0x3f183fa69e71a0a11e2,25,43),(0x6a12f3577a11fbfaf5e2,25,54),(0xcf4bd1678b7e512be0bc,29,30),(0x3c433b5995b581f89194,29,32),(0x1a2e934a69931ca4df76c,29,36),(0x6d034fd1f7fbbc1ab7a,29,40),(0x1a6c3a01b20676f247de,29,43),(0x22a7ce3df71f31a89fc6,29,45),(0x441bcf6b0a8f82c87326,29,50),(0x61214eee0528004c4f5e,30,46),(0x4221360d79aaf1a90e7c,31,31),(0x15d4e48091b102970838c,31,36),(0x132d2c8ddc15c5a4d718,31,40),(0x15d9eb7ecd50c55fa6760,31,46),(0x91e4311f641cabf1a9a8,31,50),(0x311be4f847988ded9f8a,31,56),(0x23efd60c2741817c9135a,32,46),(0x13431709ebecb9f46ee94,32,53),(0xf3b991ca29be19cf82c,34,43),(0xc4cb95b499b11f7f1670a,35,47),(0xdbabe1c3777a7da5f7c,36,38),(0x1144779894ebeb0f387,40,43),(0xae0143ea4c83e6cd750,40,47),(0x14794d8ede525f4d2d4,40,55),(0x4c9baddbada45f925824,40,56),(0xf8c5389dab53ba578a2,42,47),(0x1f18c1d71b1e72a9487,43,43),(0x5e0ca17ff3d0a57ec507,43,45),(0x62fe350cc5f34ce2ddc3,43,53),(0xdc976a1c59212316c3b,43,54),(0x2a5d079b0ad3b1dae9ab3,44,54),(0x1ddc89933564c15d6412,45,45),(0x11d3f0ecaf9849e76bda,45,52),(0xfec34c41e972e23bd8f2f,45,53),(0x2a1b52fa269920e42e8db,46,51),(0x1b2be60d8c4b4d53acf05,49,52),(0x1d56158140f7f8188cfe3,54,55),(0x189d7669cf54ea1dfc695,55,55),(0x79bcde121431b3a32980b,56,56)]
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
theorem conclusion : AffineWireTree.Solves t1333 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1333

namespace W113Vega13.C08.N1337
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1337
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1337.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0x7bb3aa43c61b3ff6bb5a,0x1101001010021,[.raw 2 0x177ddfd 6 0x13b02012702]⟩,⟨2,0xcfdd66d98f788c110d0,0x1101001020011,[.raw 2 0x177dff5 11 0x13b02012b192701261907]⟩,⟨2,0x84cf810ed0076b023b1e,0x1000100111200,[.raw 2 0x1fdf57f 10 0x131020130012f012c06]⟩,⟨2,0x1dea44967b6d36adcfa8,0x1001102111000,[.raw 2 0x1f5f57f 10 0x136012d012c06013002]⟩,⟨2,0x1b56dbab0ba9ab91db48,0x1101201010001,[.raw 2 0x177ddfd 8 0x136020b04012702]⟩,⟨2,0x11f478ed26b64b7ddc7a,0x1001100111002,[.raw 2 0x1f5f57f 10 0x1360222020306013002]⟩,⟨2,0x10ce7d7ec0e68fdcae44,0x1000100110200,[.raw 2 0x1fdf5ff 12 0x133020130012f012c020308]⟩,⟨2,0x57f29ed9e2a506e3e58a,0x2101101010001,[.raw 2 0x375ddfd 8 0x136020b04012d02]⟩,⟨2,0x1b9a254c3ab264edd87a,0x100100111200,[.raw 2 0x37df57f 21 0x12e02053b053614341e3201260a1602140a0e3711]⟩,⟨2,0x2024b46a49981ae0b33e,0x1010010200111,[.raw 2 0x1df7fd5 11 0x192d012b012a1907012c02]⟩,⟨2,0x1b52def56b44dd46a774,0x1012010000111,[.raw 2 0x1df7fd5 6 0x12f02012c02]⟩,⟨2,0xffe34a901e2443574a6,0x1010012000111,[.raw 2 0x1df7fd5 29 0xa3b0a3a05370f36053323320f2d0525022002120410020e2819012c02]⟩,⟨2,0x2433fe208db2fe2b164a,0x1110010001112,[.raw 2 0x15f7f57 12 0x1380201360132012c022208]⟩,⟨2,0x3c426ea23284b0457f44,0x100100121100,[.raw 2 0x37df75f 30 0x12e024b3a4b39193619324b2d012b012805263c1d1e190a160a0d01c819]⟩,⟨2,0x1f75e82d44f24a997330,0x110110201110,[.raw 2 0x35d7f57 10 0x127020b040136022304]⟩,⟨2,0xee643a2a8716232e9be,0x10210101110,[.raw 2 0x3df7757 8 0x127020136020b04]⟩,⟨2,0x1b491f65b74c4425342a,0x10110101120,[.raw 2 0x3dd775f 6 0x12702013b02]⟩,⟨2,0x10c04edaa4c51bc4bbe6,0x1001001210001,[.raw 2 0x1f7ddfd 10 0x1360223040127020b04]⟩,⟨2,0x139a5576a86bc4acb9e2,0x10110121100,[.raw 2 0x3dd775f 11 0x12b192701261907013b02]⟩,⟨2,0x1c0d2751a7e1c22ef48,0x1011010000211,[.raw 2 0x1d77ff5 25 0x12f02053b05370f320a310f2e0a2c0220041e021202111e15]⟩,⟨2,0x1aab7b809d6b3fcf26a,0x2010010101110,[.raw 2 0x3df7757 8 0x12d020136020b04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1337.length) := [(0x49b5c70d3d7e136a42f6,3,38),(0x2dffee298746bd7d4ff8,3,40),(0x34d2af2eae5b8e624fbc,13,54),(0xb9feb3302928ac43424e,13,58),(0x5af50c285ca309b2e2aa,15,46),(0x390b26869f62f259c3c0,15,58),(0x56c3c78f6433bdee870,16,43),(0xdeaa4248525d443b11ba,16,46),(0x1927c73641026831117e,16,58),(0x61e13da0b5f00ded7144,17,44),(0x12d262f09b41d988afce,18,44),(0x298fa6d4faf24a25bf4,20,20),(0x77b75720ac19e056cb04,20,45),(0x1a43dc7037677a5b1c4c,21,53),(0x3c0cd466845f7fe7a75c,22,22),(0x80d9c977001f7565c6a8,22,50),(0x60b1d4f2096bfe8682f4,22,54),(0xcf476bf7328927581eb8,22,58),(0x912076923cd69c2e11ec,23,34),(0x1a34b28fbffc2c301e01a,23,44),(0x1794cee6663677dc364b4,24,35),(0x3cf0d0f6317500701066,24,45),(0x29c93b8fb9dae59afd98,24,51),(0x1683557c04d136ea8644a,24,54),(0x316a5ec75aff15d6e00,25,43),(0x107f670538295c521adae,26,45),(0x50abfba4525bc929fb94,26,54),(0x8b952c24716d81b2a2,27,40),(0xc935a892b7938ceb23ca,27,50),(0x4b79ba695a87fb8d309e,28,50),(0x2c1a7a100faeb8c08658,29,29),(0x1648714f686c011295e0,29,30),(0x1ebc63f39b337dee0498,29,32),(0x9b328e4b1957e31d02a8,29,36),(0x279efd3de9ab5777bf9e,29,39),(0x75da979d27110a0b3a8,29,40),(0x22e4d0727182e1d25c88,29,51),(0x91219a82ed3fe87048c,29,54),(0x7aac224c0efb52a67a0,30,43),(0x2e7d7bffdc20fef24e14,31,31),(0x987e57f51f60606af33a,31,46),(0x1b17b55c2b20ccaedcea,31,48),(0x141ac6e50cedce0f4274,32,46),(0xa2520aacdf01e3513554,32,53),(0x18c7205c4c33a5632604,32,55),(0x1460d70eeda237ff8080,33,44),(0xa57b210839f8a8c46ed4,33,46),(0xcf540209fa27eb1ef40,34,42),(0x11357311be1db173594f4,35,54),(0x65ac2d2022dfb061b72,36,43),(0x317933a345e6128641,38,44),(0xefe11f8ea590d1371c7,38,46),(0x2ad4d059df62ad525c2,40,43),(0x9ab19924f68e3630bb8,40,47),(0x1f7d68dcb681d5435b71,40,50),(0xc42aad5e634196e7136,40,53),(0x12054664637c8d4ac5d4,41,53),(0x205d79e8744aa62202af,42,44),(0x1f760e8ed30deb721c45,42,50),(0x99b1677473ab7c12a2b,43,44),(0x9cd844f134ec0d3fbb8,43,45),(0x3484fa86d535e004c79f,43,49),(0x6ca3f01ba20458e8dd,43,53),(0x8352bf2c071fa4795e5,43,55),(0x42e5c478b77a94db14e3,43,59),(0x9a6e00ba5f691788f1b4,44,52),(0x1d6c47649e25479e5134a,45,53),(0xee2aa273b737dabeb5e7,47,49),(0xb60832f23eefec079578,47,54),(0x79ca4989fc7fef407968,57,59),(0x11da3db1b34d9589bec49,59,59)]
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
theorem conclusion : AffineWireTree.Solves t1337 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1337

namespace W113Vega13.C08.N1338
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1338
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1338.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0xa72c661dd2ace2,0x1001102111000,[.raw 2 0x1f5f57f 10 0x136012d012c06013002]⟩,⟨2,0xbceea77acaa3b0,0x10120101100,[.raw 2 0x3ddf75f 8 0x13b020137020104]⟩,⟨2,0x262b9346c17994,0x10110201100,[.raw 2 0x3dd7f5f 10 0x13b0201340223020b06]⟩,⟨2,0x199972bcc23214,0x1001100111200,[.raw 2 0x1f5f57f 10 0x131012f012c06013002]⟩,⟨2,0x23b79777a828214,0x1000100111200,[.raw 2 0x1fdf57f 10 0x131020130012f012c06]⟩,⟨2,0x49ab5d1efd0b9c,0x1101021010011,[.raw 2 0x177ddf5 8 0x137020104013b02]⟩,⟨2,0xa33e0164fb19b2,0x100100121100,[.raw 2 0x37df75f 30 0x12e024b3a4b39193619324b2d012b012805263c1d1e190a160a0d01c819]⟩,⟨2,0xecadafa5c09296,0x2101101010001,[.raw 2 0x375ddfd 8 0x136020b04012d02]⟩,⟨2,0xdccd2a3e3b245e,0x1010010002111,[.raw 2 0x1df7fd5 6 0x13a02012c02]⟩,⟨2,0x3c07e294c0c82,0x1010010001112,[.raw 2 0x1df7f57 11 0x13a02192c012b012a1907]⟩,⟨2,0x3ffbd63f4f4e4c,0x1110010001112,[.raw 2 0x15f7f57 12 0x1380201360132012c022208]⟩,⟨2,0x36c11bc77a5d56,0x1010210000111,[.raw 2 0x1df7fd5 8 0x12f022404012c02]⟩,⟨2,0x633bd3805370b0,0x1010012000111,[.raw 2 0x1df7fd5 8 0x132020c04012c02]⟩,⟨2,0x651bbb266d1b16,0x1101201010001,[.raw 2 0x177ddfd 8 0x136020b04012702]⟩,⟨2,0x5175b2f75d7d6e,0x110110201100,[.raw 2 0x35d7f5f 10 0x13b020b040134022304]⟩,⟨2,0xae6285059b0376,0x110110201110,[.raw 2 0x35d7f57 10 0x127020b040136022304]⟩,⟨2,0x27c1a41cfce24a,0x1101001210001,[.raw 2 0x177ddfd 10 0x1360223020b06012702]⟩,⟨2,0xb4a595b4ef78a,0x110012000111,[.raw 2 0x35f7fd5 10 0x130020136012d012c06]⟩,⟨2,0x1fdb03bc72971c,0x1001001210001,[.raw 2 0x1f7ddfd 10 0x1360223040127020b04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1338.length) := [(0x170393ce8facb28,1,14),(0x19c7a4ed20062e,3,40),(0x342f50d63b7b68,3,43),(0xb5b4dd7ee709c28,12,57),(0x11fc30aaafcfbe0,13,29),(0x115d416f84e93ba,13,46),(0x913774e737c3454,13,58),(0x5c8861c53794d70,16,46),(0x2b2677d4d18a574,16,50),(0x551a5e2b717b06,16,57),(0x2c9f1b00bb2e4d0,16,58),(0x223cc13a4909792,17,44),(0xa4006f89a19c4c,17,46),(0x36e0a54431f12ac,18,58),(0x2b0c1349d11ffa8,20,50),(0x3098e2f929b577e,22,58),(0x2631878b1682fc,23,44),(0x45ac628c983d4cc,24,44),(0x5f17c79986c9f1e,24,45),(0x4128ae6d261742,24,51),(0x37477aaa86c2f2c,24,54),(0x1d2cfe3a32d548,25,25),(0x4e62e0148238450,25,35),(0x23cb3eb27ffe40c,26,35),(0x182706668db11f0,26,54),(0x11b947a1b05897c,29,29),(0xa4fe09b01f898c,29,30),(0x5485c50647c7a50,29,36),(0x10567586e594898,29,44),(0x57f09f6ef5e267a,29,45),(0x53024e5cc7914de,29,46),(0x291bee744e65edc,29,53),(0x5f4a341e42e824,29,57),(0x39973325d5e8770,29,59),(0x27d3b8396b76b80,31,50),(0x1f0130792cccd6c,32,46),(0x9658dd454422a,32,53),(0xb63f042b955a40,32,57),(0x2f0ad443fa63d84,32,58),(0x262dd426cbb45cc,33,44),(0x55eb08b30c9b7ea,35,52),(0xa5b8423b72b984,35,54),(0x32df202c61dd080,35,57),(0x6e7b77d7c90fa16,35,58),(0xdbfe37ebd38de6,36,43),(0x47d611e970c35ee,36,57),(0x5b300513ac7e54,38,44),(0x7ea1daf78fbec,38,46),(0x673f769d9c18b2,40,44),(0x2c2145fc4b541,40,46),(0x5b546a4078d232,41,44),(0x11ee42d2574a6,43,43),(0x3f88413d51bd22,43,44),(0x33e7c7ec47f570,43,45),(0x790e5d8a0895ed,43,53),(0x6b846559e8d6d7,43,54),(0x2ad64254667acd,43,55),(0x55617c87821f5fd,44,54),(0x3023466b61e38b7,45,45),(0xcb1b7e884abd8a2,45,46),(0x21528aaec7cd9e1,45,49),(0x1637b6c144142b66,45,53),(0x2f157149987f949,45,57),(0x515f07976cce9b7,45,58),(0x7bc9fbdf5e897a4,46,49),(0x6735c937ea70697,46,56),(0x1d84a375a3089c7,47,47),(0x84edf047f310e2,50,59),(0x3a8f9e8d6c4504e,51,57),(0xa82f5d071b16c9,51,58),(0x196f901630ee840,55,55),(0x94aa845b0f687d,56,58),(0x6e8a44389babc37,59,59)]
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
theorem conclusion : AffineWireTree.Solves t1338 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1338

namespace W113Vega13.C08.N1339
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1339
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1339.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0xef2abe,0x201101110000,[.raw 2 0x3f5d5ff 6 0x13a02013802]⟩,⟨2,0x3a7545,0x101101210000,[.raw 2 0x375ddff 23 0x13a0202932d082b032a281f28160a1528120a1002ac11]⟩,⟨2,0x53faca,0x1001102110000,[.raw 2 0x1f5f5ff 14 0x13a0136012d0601380132012c06]⟩,⟨2,0x2197dad,0x1001102111000,[.raw 2 0x1f5f57f 10 0x136012d012c06013002]⟩,⟨2,0x30d44f4,0x1000100110200,[.raw 2 0x1fdf5ff 12 0x1330201380132012f022c08]⟩,⟨2,0xd00cff4,0x1000100111200,[.raw 2 0x1fdf57f 10 0x131020130012f012c06]⟩,⟨2,0xa0a993,0x100100111200,[.raw 2 0x37df57f 27 0x12e0205390a3614342332052d0126021d0c16021402110e0e4617]⟩,⟨2,0xa52eab,0x10210101110,[.raw 2 0x3df7757 8 0x127020136020b04]⟩,⟨2,0x49cce1e,0x100100121100,[.raw 2 0x37df75f 27 0x12e023c390a360f3419323c2d012b01280226181d0a160a0d6e17]⟩,⟨2,0x889a39,0x1012010001111,[.raw 2 0x1df7f55 8 0x12f020304013a02]⟩,⟨2,0x871c8b6,0x1210010001111,[.raw 2 0x1df7f55 6 0x13802013a02]⟩,⟨2,0x4b3e5a8,0x1101021010001,[.raw 2 0x177ddfd 6 0x13702012702]⟩,⟨2,0x3956e8,0x110100121100,[.raw 2 0x35df75f 8 0x12e020a04013902]⟩,⟨2,0x63c5647,0x110110201110,[.raw 2 0x35d7f57 10 0x127020b040136022304]⟩,⟨2,0xbb567,0x1101201010001,[.raw 2 0x177ddfd 8 0x136020b04012702]⟩,⟨2,0x2cc07,0x1012010000111,[.raw 2 0x1df7fd5 6 0x12f02012c02]⟩,⟨2,0x904930a,0x2101101010001,[.raw 2 0x375ddfd 8 0x136020b04012d02]⟩,⟨2,0x12be496,0x2010010101110,[.raw 2 0x3df7757 8 0x12d020136020b04]⟩,⟨2,0x1e879b8,0x1010010201110,[.raw 2 0x1df7f57 11 0x12d02192c012b012a1907]⟩,⟨2,0x1c78db8,0x1001011020011,[.raw 2 0x1f75ff5 8 0x13902012e020a04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1339.length) := [(0x7ce75,0,0),(0xfa41e,0,1),(0xfa5c8,0,2),(0xfa368,0,3),(0xfa4f1,0,4),(0xfa567,0,5),(0xf9e3a,0,6),(0xfa200,0,7),(0xfa59f,0,8),(0xfa0ba,0,9),(0xfa1d8,0,10),(0xfa309,0,11),(0xfa72d,0,12),(0x7d13d,1,1),(0xfa202,1,2),(0xfa2fa,1,3),(0xfa0b3,1,4),(0xfa3f1,1,5),(0xfa6ba,1,6),(0xfa340,1,7),(0xfa2b7,1,8),(0xfa510,1,9),(0xfa3ac,1,10),(0xfaa45,1,11),(0xf9e79,1,12),(0x7d114,2,2),(0xfa2eb,2,3),(0xfa187,2,4),(0xfa5cb,2,5),(0xfa3ce,2,6),(0xfa26e,2,7),(0xf9ff2,2,8),(0xfa72b,2,9),(0xfa4ee,2,10),(0xfa07f,2,11),(0xfa1d5,2,12),(0x7d18d,3,3),(0xfa35e,3,4),(0xfa32c,3,5),(0xfa332,3,6),(0xfa32f,3,7),(0xfa347,3,8),(0xfa32d,3,9),(0xfa317,3,10),(0xfa31c,3,11),(0xfa32e,3,12),(0x2bce3731,3,15),(0x191c3ae9,3,37),(0x8e37edc,3,38),(0x467131e,3,40),(0x2595d7c9,3,56),(0x7d360,4,4),(0xfa2ae,4,5),(0xfa1cd,4,6),(0xfa1c9,4,7),(0xfa402,4,8),(0xfa303,4,9),(0xfa083,4,10),(0xfa980,4,11),(0xfa218,4,12),(0x7cf3d,5,5),(0xfa5f3,5,6),(0xfa523,5,7),(0xfa26b,5,8),(0xfa0b2,5,9),(0xfa197,5,10),(0xf9e96,5,11),(0xfa54a,5,12),(0x7cd24,6,6),(0xfa208,6,7),(0xfa721,6,8),(0xfa3a2,6,9),(0xfaa88,6,10),(0xf9a01,6,11),(0xfa685,6,12),(0x7d173,7,7),(0xfa4a4,7,8),(0xfa44f,7,9),(0xfa570,7,10),(0xfa36f,7,11),(0xfa14d,7,12),(0x7d157,8,8),(0xfa3c7,8,9),(0xfa2c1,8,10),(0xfa386,8,11),(0xfa0c5,8,12),(0x7cfe8,9,9),(0xfa1e2,9,10),(0xf9d91,9,11),(0xfa752,9,12),(0x7d061,10,10),(0xfa4cb,10,11),(0xfa191,10,12),(0x7d2ea,11,11),(0xfab98,11,12),(0x7cec0,12,12),(0x221b30,12,43),(0x15d6cbe,16,43),(0x43ee5,16,46),(0x76ead1,18,43),(0x7d3085d,18,50),(0x13a12a6c,18,58),(0x7551af3,27,44),(0x1b7a540,28,44),(0x16609dc9,29,36),(0x3b2b855,29,44),(0x11bef8e5,29,45),(0x154bbd64,29,46),(0x10b710cd,29,50),(0x221f4d6c,29,58),(0xe36fcb5,31,58),(0x77ea471,32,46),(0x2dfbd082,34,44),(0x84f04895,34,50),(0x8332faca,35,53),(0x308c1411,35,57),(0x299c95,36,43),(0x58d18d25,36,46),(0x3beee85f,36,47),(0x34f78a17,36,50),(0x3fd85479,36,55),(0x110bd2,40,43),(0xfd22bc,40,46),(0x583722,40,50),(0x36a4d,40,57),(0x1c94c4c,43,44),(0x1f3873a,43,45),(0x2d33c83,43,54),(0xc72c36,43,55),(0x827bf9,43,58),(0x8e937b6,44,46),(0x7595c535,44,54),(0x51949e,44,56),(0x7449310b,45,46),(0x1a7fd953,45,47),(0x3aedd248,45,53),(0x166956f6,45,54),(0x36a32158,45,57),(0x37ed8366,46,49),(0x35caf91f,46,54),(0x67e27f7a,46,58),(0x1534245b,50,54),(0x108408a1,51,53),(0x15448d1f,52,55),(0xa74e52f,53,54),(0x1ec949fa,54,55),(0x39bcf0d4,54,57),(0xd59dc06,54,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x1f30e4d,![0,1,0,0,3,-1,-2,-1,-2,-2,-2,4,3]),(0x4635f,![0,14,4,0,27,-10,-20,-8,-20,-15,-20,40,33]),(0x15cd9dd,![1,-1,1,0,-1,-1,2,-1,0,-2,1,4,-3]),(0x1563e4,![7,17,-15,0,1,-18,0,9,9,-15,8,40,-9]),(0x248f1,![6,-1,-17,0,-7,10,-36,-10,22,18,40,-10,-19]),(61168,![16,-26,-13,0,-17,30,35,-6,-22,35,-4,30,-40]),(0xae305,![39,-12,-23,0,40,-15,-5,-13,-8,2,-12,-11,-1]),(0xbeb22,![7,-17,17,0,-1,17,17,-5,-40,0,-31,8,16]),(0x103a41,![17,-7,10,0,-23,-29,40,8,10,-6,-4,37,-34]),(0x32313,![6,-25,-14,0,-23,14,18,17,6,40,2,-36,-11]),(0x66d7e,![40,8,-22,0,18,-25,3,9,-17,-3,1,-14,7]),(0xb08d9,![2,-14,2,0,-3,40,-7,2,-31,23,-17,-33,14]),(0xf218e,![17,-4,16,0,0,-3,0,-15,-29,-1,-18,40,11]),(0x116505,![14,-6,-19,0,40,-10,-28,-3,7,-12,-13,-8,17])]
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
theorem conclusion : AffineWireTree.Solves t1339 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1339

namespace W113Vega13.C08.N1340
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1340
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1340.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0xb45a3377d4c3a4252,0x1000100111200,[.raw 2 0x1fdf57f 8 0x131020130020904]⟩,⟨2,0x3ddcacd6885630fb2,0x1000100110200,[.raw 2 0x1fdf5ff 12 0x1330201380132012c020908]⟩,⟨2,0x7d92c79fc07be13a2,0x100100121100,[.raw 2 0x37df75f 25 0x12e0219361932192d012b01260a1d0a190a14140d32034b15]⟩,⟨2,0x5c82154a200df77ca,0x1001102111000,[.raw 2 0x1f5f57f 10 0x136012d012c06013002]⟩,⟨2,0x4c7814054f473df18,0x10110201100,[.raw 2 0x3dd7f5f 14 0x139013501320601340223020b06]⟩,⟨2,0x328891fb729734aa6,0x10120101100,[.raw 2 0x3ddf75f 12 0x13901350132060137020104]⟩,⟨2,0x156bfc0649196b6e4,0x1001100110200,[.raw 2 0x1f5f5ff 12 0x13302090401380132012c06]⟩,⟨2,0x242bbea67d884fd94,0x1010012000111,[.raw 2 0x1df7fd5 8 0x132020c04012c02]⟩,⟨2,0x60a996f50e71f7b4,0x1012010000111,[.raw 2 0x1df7fd5 6 0x12f02012c02]⟩,⟨2,0x13a5092c6d0536d06,0x1110010001211,[.raw 2 0x15f7f75 12 0x1380201330132012c020908]⟩,⟨2,0xf70ecc62f062ad48,0x110110201100,[.raw 2 0x35d7f5f 12 0x13901350130060134022304]⟩,⟨2,0x270be7e4054e8ff78,0x1010010200111,[.raw 2 0x1df7fd5 11 0x192d012b012a1907012c02]⟩,⟨2,0x506b93c8b29c1e400,0x110110201110,[.raw 2 0x35d7f57 10 0x127020b040136022304]⟩,⟨2,0x26b0682a516fda778,0x1101021010011,[.raw 2 0x177ddf5 12 0x13702010401390135013206]⟩,⟨2,0x1caa4fa10d4605dc8,0x1201011010011,[.raw 2 0x1f75df5 8 0x137020104013902]⟩,⟨2,0x7166c947ebee96f68,0x121101010001,[.raw 2 0x375ddfd 32 0x1c8397d377d364b32322f052b0328072601961d281c141b320904a619012d02]⟩,⟨2,0x27a822c4d3f615204,0x1101201010001,[.raw 2 0x177ddfd 8 0x136020b04012702]⟩,⟨2,0x32bbd46e0fa211152,0x110012000111,[.raw 2 0x35f7fd5 10 0x130020136012d012c06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1340.length) := [(0x259a9b7c2a8b7ad130,1,14),(0x1cfa2c7a4165865164,1,46),(0x26359f14d566746e18,3,13),(0x15f6cc509374bc1a0c,3,16),(0x46167a91e0a2b10a6c,3,18),(0x1fb81fe03405002560,3,19),(0x1ed91182d78887a2f8,3,32),(0x25cd4cb65a2796be6,3,41),(0x42ea64676ae6dc452,3,43),(0x1b856c7a7fcd56640,13,29),(0xb497bf0609000d3c,13,43),(0xbeb34ed0349b97e3a,13,46),(0x1232a957c3104f7a,16,43),(0x14b92d366adc1dfeac,16,46),(0x11dedd8c546cc30fc6,19,46),(0x2c29bab3f553e7ed4,20,50),(0xac2ddf2b9906f8e6a,20,57),(0x1d0d90ef7575e2a84,22,22),(0x3d70ff84af20a14c,22,25),(0xa585cd5a4efd7d95c,22,35),(0xd90acb8ab486dd0b6,24,44),(0x1a12bc9f258e2a602a,24,54),(0xee2aa05db6468a73c,24,57),(0x9c1c02170eb621f24,25,25),(0x1bb5ff7fede4af99c,25,26),(0xe9143d26cc7214f0a,25,46),(0x1721e0c52e2a061418,25,54),(0x5693ce47f3831a1e0,26,35),(0x1118e8454ea1db9ba,27,50),(0x9712b89f3017aac30,29,29),(0x53b76aed4b68c64ec4,29,36),(0x3f15db19fca9ade68,29,45),(0x894e12d99cad00952,29,49),(0x8cba1a7db8ae2248e,29,50),(0x1993bb9fa0cc80708,29,51),(0x22b37da1c09f88f9aa,29,53),(0x10b467bda9bdeb932,29,57),(0x13ad55eec8185d6c0,30,46),(0x16ff0b8a1740327a46,31,50),(0xbaf684ff7b2aca392,33,46),(0x4ae33e2dd4533133fc,34,50),(0x660003640a24bddfde,35,52),(0x3b3daddf34997924c,36,43),(0xc4e289199fcf201020,36,45),(0xf300b054e19b137c4,36,46),(0x53b63107a741247c,38,54),(0x39f271e50e7d4dc4b1,39,44),(0x3f258ff7dc97264be2,39,50),(0x263fcdae25e018c10c,39,57),(0x1093da58e7b55ea5,42,50),(0xd86ded2774f17b90,43,45),(0x4cd9b5b3a1fdaed29,43,53),(0x380b9d780fa2b1659,43,54),(0x20e3c578080d2b5ff,43,55),(0x1371bfcc8e161936,43,56),(0x4c03788cf989058d4,43,57),(0xd32ea9223e121e401,44,44),(0x2f8be351c15a0fe2a2,44,53),(0x4d9235b26e72aa1f65,44,54),(0x4780391148de44dee4,44,57),(0x11377c9b8c53b51fb3,45,49),(0xbbe484e6fed11093f2,45,53),(0x13928977cc5580590d,45,54),(0x292732e5bd48d4b3b8,45,56),(0x20a9e34c67aedd92ed,46,46),(0x1f57fe1817f6e96e84,46,51),(0xb344e747bf813b755,47,47),(0x1394a8a5bfd8d8652e,49,49),(0x32aaad659d2edbcf07,50,53),(0x3ebb04f3835130bdaf,50,57),(0x3f68cac1c0936657f,52,55),(0x1fb3f6a24ecece217c,53,53),(0x12c50e3c4261a2d8d2,53,57),(0x8339af5b5b608b0d2,56,56)]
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
theorem conclusion : AffineWireTree.Solves t1340 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1340

namespace W113Vega13.C08.N1341
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1341
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1341.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x3d6af,0x1000100111200,[.raw 2 0x1fdf57f 10 0x131020130012f012c06]⟩,⟨2,46419,0x1001100111200,[.raw 2 0x1f5f57f 10 0x131012f012c06013002]⟩,⟨2,60783,0x1001102111000,[.raw 2 0x1f5f57f 10 0x136012d012c06013002]⟩,⟨2,0x21e72,0x100100121100,[.raw 2 0x37df75f 25 0x12e0219361932192d012b01260a1d0a190a14140d32034b15]⟩,⟨2,35071,0x101102111000,[.raw 2 0x375f57f 10 0x12c0201360130012d06]⟩,⟨2,17801,0x102101111000,[.raw 2 0x37dd57f 6 0x12c02012f02]⟩,⟨2,28151,0x101101211000,[.raw 2 0x375dd7f 11 0x12c02192d012b012a1907]⟩,⟨2,33435,0x1010010200111,[.raw 2 0x1df7fd5 11 0x192d012b012a1907012c02]⟩,⟨2,42338,0x1010210000111,[.raw 2 0x1df7fd5 8 0x12f022404012c02]⟩,⟨2,38860,0x1012010000111,[.raw 2 0x1df7fd5 6 0x12f02012c02]⟩,⟨2,4660,0x1101211010001,[.raw 2 0x1775dfd 12 0x13601350130020b08013702]⟩,⟨2,0x2345a,0x110110201110,[.raw 2 0x35d7f57 10 0x127020b040136022304]⟩,⟨2,33126,0x1101201010001,[.raw 2 0x177ddfd 8 0x136020b04012702]⟩,⟨2,52278,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,32661,0x1011011020011,[.raw 2 0x1d75ff5 25 0x19361932192d012b01260a1d0a190a14140d32034b15012e02]⟩,⟨2,39509,0x1101001210001,[.raw 2 0x177ddfd 10 0x1360223020b06012702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1341.length) := [(1076,0,0),(2152,0,1),(2342,0,2),(2567,0,3),(2054,0,4),(2455,0,5),(2312,0,6),(1722,0,7),(2060,0,8),(1901,0,9),(2624,0,10),(2189,0,11),(2214,0,12),(812,1,1),(1594,1,2),(2005,1,3),(2444,1,4),(1913,1,5),(2234,1,6),(2976,1,7),(2698,1,8),(2753,1,9),(1908,1,10),(2489,1,11),(2420,1,12),(0x268c78,1,45),(542,2,2),(1793,2,3),(2688,2,4),(1672,2,5),(2648,2,6),(3006,2,7),(2843,2,8),(2785,2,9),(1688,2,10),(2087,2,11),(2480,2,12),(921,3,3),(2612,3,4),(1855,3,5),(2220,3,6),(2385,3,7),(2281,3,8),(2543,3,9),(1744,3,10),(0x490b15,3,11),(0x8c4e5,3,12),(0x220c7,3,13),(0xfedda,3,16),(0x404c8,3,29),(0x8d4e9,3,32),(0x9be3f,3,36),(0x1c948,3,40),(0x2140e,3,43),(0x475ba,3,46),(0x76890,3,51),(0x2f961,3,54),(751,4,4),(2686,4,5),(1970,4,6),(1978,4,7),(2059,4,8),(1539,4,9),(3034,4,10),(2543,4,11),(1660,4,12),(909,5,5),(2323,5,6),(2468,5,7),(2413,5,8),(2493,5,9),(1833,5,10),(2110,5,11),(2234,5,12),(1134,6,6),(1904,6,7),(1978,6,8),(2079,6,9),(2082,6,10),(1683,6,11),(2054,6,12),(790,7,7),(1577,7,8),(1969,7,9),(2344,7,10),(2311,7,11),(2468,7,12),(0x75f82,7,55),(756,8,8),(2212,8,9),(2030,8,10),(2109,8,11),(2545,8,12),(637,9,9),(2897,9,10),(1970,9,11),(1597,9,12),(15049,9,40),(778,10,10),(2381,10,11),(2630,10,12),(1292,11,11),(2091,11,12),(716,12,12),(7029,13,43),(0x1e127,13,53),(0x27d7b,13,55),(15952,16,43),(0x1e0ae,16,46),(8542,18,43),(0x36301,24,35),(2324,25,38),(14758,25,43),(0xeb4f4,29,36),(1625,29,40),(0x708d8,29,55),(0x1a385,32,46),(0x1bfd9,32,53),(9859,34,38),(42786,34,43),(0x6676f,34,50),(0x61432,34,55),(0x4b7d4,35,35),(0x1dbcd1,35,53),(0x2396f1,35,54),(0x12c3b2,35,55),(37335,36,38),(0x11168f,36,46),(0x1aa82,36,47),(0x1989e3,36,50),(2109,38,46),(11119,38,53),(20760,38,55),(601,40,43),(19825,40,46),(2113,40,47),(41574,40,50),(6054,40,55),(39783,43,45),(34171,43,53),(73764,43,54),(0xaeecf,44,44),(0x600c5,44,50),(0x1494d5,44,53),(0xa798d,44,54),(0x42203,45,45),(0x79557,45,47),(42245,45,52),(0x301baf,45,53),(0x86b9a,46,46),(0x8e761,46,49),(0x6e481,46,54),(0x14683c,46,55),(0x5444c,47,55),(65204,50,53),(0x16c6a3,50,55),(0x30f85,51,53),(0x1fffe2,53,54),(0x14a528,53,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(149,![23,-32,26,-6,-40,11,2,20,8,21,-17,-14,-28]),(164,![3,-5,-34,-2,1,-12,-3,37,40,-27,31,10,-35]),(1329,![12,-17,22,0,-22,8,26,-17,-10,18,-26,-40,6]),(56900,![1,1,-2,-2,-3,1,0,4,0,3,3,-3,-3]),(1311,![23,-29,-40,-20,39,-22,8,17,11,31,-29,1,14])]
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
theorem conclusion : AffineWireTree.Solves t1341 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1341

namespace W113Vega13.C08.N1343
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1343
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1343.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x5e3fd13d1dd2255289f8,0x100100111200,[.raw 2 0x37df57f 8 0x12e02012f020604]⟩,⟨2,0x24b374e809234654b206,0x1000100110200,[.raw 2 0x1fdf5ff 27 0x1330219361932282f462c012b0a1f021d02180216160e64034b17]⟩,⟨2,0x1d4a811d670d8043ee96,0x1000100120100,[.raw 2 0x1fdf7df 29 0x1330219360a351932142f322c012b061f061d02180216160d64034119]⟩,⟨2,0x779fd53e406241d42e48,0x1000210101100,[.raw 2 0x1ff775f 26 0x13702012901261421401d0a1c0a1b0a1a0a140a130a0d01d215]⟩,⟨2,0x184868507c86d914e63c,0x1012010000111,[.raw 2 0x1df7fd5 6 0x12f02012c02]⟩,⟨2,0x24f88fddcf31795aa0b4,0x101101211000,[.raw 2 0x375dd7f 11 0x12c02192d012b012a1907]⟩,⟨2,0x424ec4d8b7b11a383478,0x1000110201100,[.raw 2 0x1fd7f5f 23 0x1370205361e230220081d021c021a02150213020d1913]⟩,⟨2,0x2c732030da79861f0994,0x1010010200111,[.raw 2 0x1df7fd5 11 0x192d012b012a1907012c02]⟩,⟨2,0x14fa9e9c2e4ef0580a9a,0x10012000111,[.raw 2 0x3df7fd5 8 0x13202012c020c04]⟩,⟨2,0x15c0a6916bfb4ead9fd0,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0x6f9be454b01e55980fe,0x10210000111,[.raw 2 0x3df7fd5 26 0x1823728362d322d2f022b0527341d021b02105f13012c020c04]⟩,⟨2,0x571518bbfbfb4347664,0x1010010201110,[.raw 2 0x1df7f57 11 0x12d02192c012b012a1907]⟩,⟨2,0xe78045b15029582d5d8,0x111011020011,[.raw 2 0x3575ff5 27 0x19360a351932052f232c012b061d061b02180216160d4117013102]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1343.length) := [(0x97d170d7419457939444,3,16),(0x18455bf19b63c40a5643c,3,31),(0x286b9f102d85aca84998,3,40),(0x219f29fd141b755d2cf8,3,41),(0x1917ed8d4a17613dfe64,3,42),(0x42975fdc95f830e39656,13,54),(0x7ba930af81e2e5b8e08,14,14),(0x10cd918ebd4f8a9082c,14,18),(0x89d1007d9c0fe0ee53d0,15,54),(0x56f248d524cb2d083b6,16,43),(0xa0fe811552343783f736,17,52),(0x8cc9fab7c7edc7fa3d14,18,52),(0x3bc9b85adfc0b66947d0,19,46),(0x3831cec7196b83335ce,19,52),(0xf84bfa258adbbd40820,20,20),(0x177dce038f7eb24b90f48,20,35),(0xc54e51632fb403a4243c,20,50),(0x87f113dbabe162673b6e,20,51),(0x9d2fd12af096952162,20,54),(0xdb19963aee28720ba1d6,20,55),(0x163cd2393beb4f955bd0,21,55),(0x3d0a42d415d3df28275c,22,22),(0xbac3490da9ef4d2c4758,22,29),(0x121fbfe596c13d90ab570,23,35),(0x3f0486c2d934e8092440,24,35),(0x7726388efe2d8db129ca,24,44),(0x1493403cc38274a6962,24,51),(0x16c8cbc4820aec98ba0,25,25),(0x5cec0840928c79a19bc,25,43),(0x132aa4c073d1d82ea430,25,55),(0x107dcb058cfff34a36a78,26,45),(0x8a91e27a5150d93b3ea0,26,55),(0x2d75805a45e6e2eabe06,27,55),(0x163dc3c4d240e2facd74,28,29),(0x575e850b488c198b3826,28,50),(0x987d23e3e4551153425c,29,29),(0x101f53cdc78b7ddb4f40a,29,39),(0x5b597966e11b112b96a,29,43),(0x1550f7892a388d0ecf5be,29,44),(0x3729161d54bb94861d6,29,46),(0xb9a0a8c63159ba4a45ac,29,50),(0xec2b93c915fc33f72b04,29,51),(0x1417fbefd32ec71ab64e,30,49),(0x13124455be6f0711517c,30,55),(0x1c87c99dd143c899b798,32,46),(0x2d7a01fb2d9f8392d386,32,49),(0x2938488bc5937c389d10,32,51),(0x7127cc325e86d2b12de,32,52),(0x437fa7492b882c7540d4,33,35),(0x1a3894952dc358b0d676,33,45),(0x6a3c2602591a46c3955a,33,46),(0x5d54f2eb87c3e6a727c8,33,54),(0x1cdc37eda51a800916fa,35,38),(0x154711337c5aa255417c,35,41),(0x4a45730afe90e0f86ec,35,42),(0xa46b0c551024b4dcd34,36,43),(0xa8cfd09b779ea79f18f,38,46),(0x2781be029a8c45d0608,38,54),(0x1556b85b4ef330902792,38,55),(0xb2143ed14cd2bc411065,39,39),(0x6c72eb3722cb2bb9f26,39,43),(0x5c7de4d818d371aa6af5,39,50),(0x413042d564d49793eb,40,43),(0x332c8d8018f56805cfb,40,50),(0x2a1cfd4df125b9d712e,40,54),(0x294c5d7c0229772467,41,43),(0x9f4ca9f08ea25313a5,41,46),(0xb3442a5ea7bb830dd9c,41,55),(0x1d19e4bd487279848192,42,50),(0xf1d984e6cf619ed9a8,43,43),(0x4ddd7c900c08585faba,43,44),(0x4748e0f0c55b53c2698,43,45),(0x71856b3e2191da69333,43,49),(0x504b7c29e9ae751daa7,43,53),(0xf7842b079f101acfaa8,43,55),(0xfea9c6957c84aed8bfee,44,44),(0x63d77b59f6f8549600ab,48,52),(0xec5fc13c498007231cf,50,50),(0x17036ece68d8bf731abff,52,54)]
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
theorem conclusion : AffineWireTree.Solves t1343 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1343

namespace W113Vega13.C08.N1350
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1350
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1350.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0x1686d1bf56d5dcc3898,0x1110010001211,[.raw 2 0x15f7f75 14 0x138020b0401330132012f022c08]⟩,⟨2,0x3d860722d5be4131dfe,0x1100100111200,[.raw 2 0x17df57f 12 0x12e020c040132012f012c06]⟩,⟨2,0x2bafe27d903be1becd8,0x1000110121100,[.raw 2 0x1fd775f 8 0x131020704013702]⟩,⟨2,0xad741eaedfd503ace70,0x210010000111,[.raw 2 0x3df7fd5 8 0x13c02012c020c04]⟩,⟨2,0x5c2de2a252a719fd102,0x110010000211,[.raw 2 0x35f7ff5 10 0x13c02013a020c020606]⟩,⟨2,0x1e5fd777b044d9cdd66,0x1012010000111,[.raw 2 0x1df7fd5 6 0x12f02012c02]⟩,⟨2,0x85142fb8b3396256a24,0x110010001211,[.raw 2 0x35f7f75 12 0x13b020133012f012c020608]⟩,⟨2,0x4e41d9f3e9d50dd3d86,0x100100111200,[.raw 2 0x37df57f 8 0x12e02012f020604]⟩,⟨2,0x546b875f93f8941d5e8,0x201101111000,[.raw 2 0x3f5d57f 8 0x12c02013c020c04]⟩,⟨2,0xce29b094b7460137bb8,0x100100121100,[.raw 2 0x37df75f 37 0x12e024b3801fa3701af3501fa3401fa32322f01af2d032b052808261e190a14500d04bf1b]⟩,⟨2,0x2fa86051b39dd79eda6,0x1000100111200,[.raw 2 0x1fdf57f 28 0x13102193b323a193732363232322c012b01281e1b0a193c0e01c817]⟩,⟨2,0x11b85a915c24130288e,0x1000100121100,[.raw 2 0x1fdf75f 30 0x13102193b193732363232322c012b0128141d0a1b0a191418280d019619]⟩,⟨2,0x549dd31adffb86006da,0x1001121111000,[.raw 2 0x1f5d57f 8 0x135020604013c02]⟩,⟨2,0x8c0d8e586e423dc8b18,0x111011020011,[.raw 2 0x3575ff5 30 0x193b193732363232322c012b0128141d0a1b0a191418280d019619013102]⟩,⟨2,0x2e6ef4ac81b1725df0,0x111011000211,[.raw 2 0x3575ff5 28 0x193b323a193732363232322c012b01281e1b0a193c0e01c817013102]⟩,⟨2,0x30a2fcecd26acf366ea,0x1111001020011,[.raw 2 0x157dff5 13 0x137020c04193d012b01261907]⟩,⟨2,0x60413dedb4320a8346,0x1011011020011,[.raw 2 0x1d75ff5 37 0x4b3801fa3701af3501fa3401fa32322f01af2d032b052808261e190a14500d04bf1b012e02]⟩,⟨2,0x3a093304cfb80793c9c,0x1010010201110,[.raw 2 0x1df7f57 11 0x12d02192c012b012a1907]⟩,⟨2,0xb71f6a70e66a31b733e,0x1000110101120,[.raw 2 0x1fd775f 8 0x13d020c04013702]⟩,⟨2,0x5779bf50f8563fcf84,0x111001010021,[.raw 2 0x357ddfd 8 0x13702013d020c04]⟩,⟨2,0xc0594e9122ac11b54bc,0x1010010101120,[.raw 2 0x1df775f 10 0x12d02013c0134012c06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1350.length) := [(0xb0e1877ee29ff4d074,3,41),(0x191b3dbffde95d744d18,13,29),(0x4fdb48df104ca08e97c,13,52),(0xe5bebc4fd2dbc85d5c,13,56),(0x6c854c2a5790ef8605c,14,14),(0x11d4444dc1d01a1b42f6,14,56),(0x1c0adfc0b1d70ecbfc88,15,56),(0x7ec7cf46fe68a227c84,16,32),(0x394b5d8a3e3231846d0,16,44),(0xdaae68167a764214574,16,56),(0x2d85a4ba22048116f62,16,59),(0x339d570a15fda15245ae,17,49),(0x3d1d8cc48ae2c3690b4,18,18),(0x10e51ce5efc441f81176,18,56),(0x15585adfc592dca5af0,18,57),(0x9e4277602bd7b203d90,20,44),(0x2225bcb359b4f769ba3c,20,50),(0x391b4801b70b56074782,20,61),(0x6318586c392c3ee3e66,21,53),(0x17625a8571419454656e,22,37),(0x35b1877f220aa9a2b5c,22,53),(0x160186e26d8b7435894e,23,45),(0x612b8f2194b84cb4b28,23,61),(0xd18ed8d994247a52774,24,61),(0x33620e7f44688176088,25,25),(0x1747c701e5442e22435c,25,45),(0x44e27f06de9d3955f0c,25,52),(0x1d3c5695bf9479026f76,25,53),(0x1202dc96eb1737a57f78,26,45),(0x3ee41b61837d471b228,26,56),(0x4a60ba1cbd9d18888c,28,40),(0x28e6718f3e61db895428,28,61),(0x27d9216647ec8f5930c,29,29),(0x1cbcea40f6e707ccb20,29,30),(0x612c50f73fa40aa125c,29,32),(0x22aa7475ebb43483c8,29,36),(0xcf0cb2c088f1c315b2,29,40),(0x61f18d74f099579bfaa,29,50),(0x556d6e2fe3ceabf31ce,30,50),(0x1199b05dbf021d37421c,31,36),(0xff07f1114af7ccf4966,31,61),(0xac6ef622d2452ebb308,32,36),(0x817d1d774cb3ee679f8,32,61),(0x5b87c76865472d3638e,33,44),(0x1b25b2132aa6682e3dff,37,50),(0xa3395d38a5257b0be1a,38,44),(0x3f95f624346a477b42d,38,45),(0x16bb73ad070cd4a2f64,38,50),(0x18be545208f61eba019,38,58),(0x116d2a5f1b8d3ddf889,38,61),(0x2bdf72be8827aaf593,40,40),(0x4896d4fa45afa6fff8,40,43),(0x1d318fb98cc2092ad97,40,45),(0x2a19f541ebbb58b7cf8,40,50),(0x153c77994b782fbaae,40,54),(0x52bba167d744fd3f332,40,56),(0x2fc90e325b860c6f4a6,40,58),(0x4176dae79195e7bed0,40,61),(0x4e72c1a09ea5abb70d,41,44),(0x35df1c0853e345dd1d4,42,44),(0x4a9b4102ccfdec6a02d,42,61),(0x95d1f342b7f2cf04de,43,56),(0x18bd06dff5c3e0fa5db,43,60),(0x7c1c73724eb3443dbed,43,61),(0x8a44846c6a0fc0edd4c,44,49),(0x21db70062825b47640e7,44,51),(0x22617ec3288d983c3129,46,49),(0x12c2d66176172843c89a,49,57),(0x1c28b9ad202a68fd3640,50,50),(0xb6f4a8c04a8031deda8,51,59),(0x9e37037aa52e8bc0443e,54,56)]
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
theorem conclusion : AffineWireTree.Solves t1350 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1350

namespace W113Vega13.C08.N1351
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1351
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1351.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x6f029d7,0x1201101111000,[.raw 2 0x1f5d57f 8 0x12c020c04013c02]⟩,⟨2,0x7a271dc,0x110010000211,[.raw 2 0x35f7ff5 25 0x13c02053d053a05340a320531052d052c0217021406111415]⟩,⟨2,0x8b746da,0x210010000111,[.raw 2 0x3df7fd5 8 0x13c02012c020c04]⟩,⟨2,0x29661a6,0x110020000111,[.raw 2 0x35fffd5 8 0x13c020135020604]⟩,⟨2,0x2e1de62,0x100100111200,[.raw 2 0x37df57f 25 0x12e020a3d053a0538053414320219021706140211080e2315]⟩,⟨2,0x2bb49db,0x1000100111200,[.raw 2 0x1fdf57f 28 0x13102193b323a193732363232322c012b01281e1b0a193c0e01c817]⟩,⟨2,0x388151b,0x1000100121100,[.raw 2 0x1fdf75f 30 0x13102193b193732363232322c012b0128141d0a1b0a191418280d019619]⟩,⟨2,0x43ad947,0x20110101110,[.raw 2 0x3fd7757 6 0x12702013d02]⟩,⟨2,0x8df1f8d,0x1000110121100,[.raw 2 0x1fd775f 8 0x131020704013702]⟩,⟨2,0x14062dd,0x111011020011,[.raw 2 0x3575ff5 30 0x193b193732363232322c012b0128141d0a1b0a191418280d019619013102]⟩,⟨2,0xd9b39e,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0x198230f,0x1121001010001,[.raw 2 0x177ddfd 6 0x13d02012702]⟩,⟨2,0x18249e5,0x101101010021,[.raw 2 0x375ddfd 10 0x13c0134012c06012d02]⟩,⟨2,0x646cc31,0x1010010201110,[.raw 2 0x1df7f57 11 0x12d02192c012b012a1907]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1351.length) := [(0x1d8702,0,0),(0x3b0fba,0,1),(0x3b12ed,0,2),(0x3b10bd,0,3),(0x3b13d3,0,4),(0x3b0e46,0,5),(0x3b116d,0,6),(0x3b1185,0,7),(0x3b10f1,0,8),(0x3b0f1a,0,9),(0x3b10b9,0,10),(0x3b1095,0,11),(0x3b10d3,0,12),(0x1d872a,1,1),(0x3b131d,1,2),(0x3b10ab,1,3),(0x3b1015,1,4),(0x3b1032,1,5),(0x3b0fcb,1,6),(0x3b1039,1,7),(0x3b13fb,1,8),(0x3b0f28,1,9),(0x3b10f3,1,10),(0x3b104b,1,11),(0x3b100b,1,12),(0x1d885b,2,2),(0x3b10be,2,3),(0x3b0ec6,2,4),(0x3b1303,2,5),(0x3b1168,2,6),(0x3b109c,2,7),(0x3b0dde,2,8),(0x3b130d,2,9),(0x3b0b88,2,10),(0x3b1180,2,11),(0x3b128a,2,12),(0x2febc068,2,45),(0x1d8866,3,3),(0x3b107a,3,4),(0x3b10cd,3,5),(0x3b10fc,3,6),(0x3b110c,3,7),(0x3b10d6,3,8),(0x3b10c3,3,9),(0x3b1108,3,10),(0x3b10f0,3,11),(0x3b10a8,3,12),(0x4a1b052,3,49),(0x41d1bdec,3,51),(0x1d8672,4,4),(0x3b13ab,4,5),(0x3b0f72,4,6),(0x3b1084,4,7),(0x3b10f8,4,8),(0x3b11db,4,9),(0x3b1246,4,10),(0x3b10b6,4,11),(0x3b0f7a,4,12),(0x1d8738,5,5),(0x3b10b7,5,6),(0x3b1157,5,7),(0x3b11e9,5,8),(0x3b0db0,5,9),(0x3b109f,5,10),(0x3b1127,5,11),(0x3b10ad,5,12),(0x1d88d0,6,6),(0x3b11ca,6,7),(0x3b1040,6,8),(0x3b1247,6,9),(0x3b0ffc,6,10),(0x3b0fc0,6,11),(0x3b0f9c,6,12),(0x10d8aca2,6,51),(0x1d88cb,7,7),(0x3b0f48,7,8),(0x3b120d,7,9),(0x3b0fce,7,10),(0x3b1000,7,11),(0x3b1038,7,12),(0x19c3aa49,7,51),(0x1d86f8,8,8),(0x3b12d7,8,9),(0x3b1188,8,10),(0x3b1222,8,11),(0x3b1364,8,12),(0x1d8805,9,9),(0x3b1157,9,10),(0x3b0f39,9,11),(0x3b0f07,9,12),(0x24745d53,9,44),(0x1d8bc3,10,10),(0x3b1034,10,11),(0x3b1030,10,12),(0x1d8899,11,11),(0x3b110a,11,12),(0x1d8841,12,12),(0xc08ccd36,12,51),(0x228d8b3d,13,56),(39557,14,43),(0xee50b37,14,45),(0x2b01c652,15,44),(0x59739b,16,43),(0x35c392,16,45),(0x1009b328,17,44),(0x1fecb7b9,17,45),(0x486e7c,18,53),(0x637d2a6,19,44),(0x15cd1a87,20,45),(0x4b11ea9,23,53),(0x1398da0,24,45),(0xc99fd37,24,53),(0x31b32d8,25,36),(0x9757154,25,50),(0x8660c8f,25,53),(0x5dc7a4d,25,56),(0xe5c663e,27,45),(0x14b40fc7,28,44),(0x10b71e90,29,44),(0x5eb0c8b,30,45),(0x25bca83,30,50),(0xb58d441e,35,53),(0x1459cfe7,35,60),(0x2c28911a,36,46),(0x84b00481,36,50),(0xa70f6f67,36,58),(0x546363e9,36,59),(0x4ea3cb5f,36,60),(0x6c4141,37,43),(0x148c12a4,37,50),(0x46b296,38,45),(0x13d798,38,49),(0x45e31d,38,51),(0x178019a7,39,50),(0x9b0e2c,40,44),(0x12fe8d1,40,52),(0x60daed6,40,56),(0x991434,40,57),(0x4f855d,40,59),(0x2e0b2df,42,44),(0xd5ec42,42,50),(0x9d0985,42,53),(0xe3c8cc9,44,61),(0x584dd4f,45,54),(0x202bfffb,45,58),(0x2e22651,46,53),(0xdef0c0e,46,56),(0x211c80c9,49,53),(0x12d72a0f,49,59),(0x550b65f,50,50),(0x48f67af5,50,53),(0x23a6d4b5,50,54),(0x1e3c9da9,51,54),(0x44f4bd6,52,61),(0x207b20c7,53,58),(0x5e6d9780,54,56),(0x1fb679f6,56,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(69746,![36,-8,-16,0,-40,36,-12,-3,6,6,-4,-1,-11]),(0x6f37d,![2,7,-36,0,15,2,-8,-5,2,-5,40,-1,-4]),(0x502a9f8,![1,2,-1,0,1,1,0,-3,-3,1,-2,2,4]),(0x11cedc5,![0,0,1,0,0,1,-2,-2,3,-4,-1,1,1]),(0x4a6ff,![3,-1,-8,0,-4,-6,22,16,-29,40,6,-13,-7]),(0x4cd74,![40,-26,-35,0,-25,40,-9,27,-3,-23,10,13,-22]),(0x132099,![4,35,-40,0,22,4,-2,-16,-2,-10,16,1,14]),(0x8a51e0,![1,2,0,0,-4,1,-2,0,3,3,0,-2,-3]),(0x2ac77,![18,-20,22,0,-3,18,-4,21,-25,-8,-40,-1,-23]),(0xe6ed9,![16,-2,-40,0,-4,16,-14,25,3,-23,18,26,-14]),(0x4ebf8,![9,15,-22,0,-5,9,11,4,-40,40,1,1,9])]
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
theorem conclusion : AffineWireTree.Solves t1351 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1351

namespace W113Vega13.C08.N1352
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1352
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1352.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x23db6,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13c02013002]⟩,⟨2,0x38bc3,0x110012000111,[.raw 2 0x35f7fd5 6 0x13002013c02]⟩,⟨2,0x39ce0,0x1000110121100,[.raw 2 0x1fd775f 8 0x131020704013702]⟩,⟨2,0x1ebc2,0x1000100121100,[.raw 2 0x1fdf75f 30 0x13102193b193732363232322c012b0128141d0a1b0a191418280d019619]⟩,⟨2,47108,0x110010001112,[.raw 2 0x35f7f57 11 0x13b02193c012b012a1907]⟩,⟨2,54176,0x110010002111,[.raw 2 0x35f7fd5 6 0x13b02013c02]⟩,⟨2,94918,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,61882,0x1010010201110,[.raw 2 0x1df7f57 11 0x12d02192c012b012a1907]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1352.length) := [(1068,0,0),(2860,0,1),(2579,0,2),(4316,0,3),(3234,0,4),(3288,0,5),(2534,0,6),(2369,0,7),(2565,0,8),(3164,0,9),(2944,0,10),(3037,0,11),(3028,0,12),(1976,1,1),(2113,1,2),(3028,1,3),(2688,1,4),(3094,1,5),(2906,1,6),(2027,1,7),(2877,1,8),(3134,1,9),(3638,1,10),(3253,1,11),(3168,1,12),(0x6dc14,1,54),(2145,2,2),(2947,2,3),(2499,2,4),(2892,2,5),(2776,2,6),(3252,2,7),(2282,2,8),(2990,2,9),(1494,2,10),(3567,2,11),(3537,2,12),(783,3,3),(3154,3,4),(2201,3,5),(3035,3,6),(2449,3,7),(2257,3,8),(2419,3,9),(2487,3,10),(2936,3,11),(3288,3,12),(0x154ce9,3,51),(1896,4,4),(2630,4,5),(2650,4,6),(2489,4,7),(2611,4,8),(2624,4,9),(2720,4,10),(2623,4,11),(2758,4,12),(1261,5,5),(3193,5,6),(2725,5,7),(2890,5,8),(2663,5,9),(3193,5,10),(2680,5,11),(2968,5,12),(1430,6,6),(3071,6,7),(3038,6,8),(3118,6,9),(2862,6,10),(3091,6,11),(2858,6,12),(2272,7,7),(4099,7,8),(2636,7,9),(2955,7,10),(1846,7,11),(1455,7,12),(0x123cb4,7,56),(2080,8,8),(2735,8,9),(3534,8,10),(2163,8,11),(1572,8,12),(1411,9,9),(2928,9,10),(2949,9,11),(3173,9,12),(2046,10,10),(2641,10,11),(2256,10,12),(1605,11,11),(3869,11,12),(0x70d74,11,45),(0x6b6f8,11,56),(2275,12,12),(6545,13,25),(0x22eaf,13,34),(41897,13,35),(0x4af04,13,56),(43546,13,60),(0x1afc1,14,45),(0x1f721,14,51),(0xc8557,14,54),(7640,16,43),(0x5c59c,16,44),(0x55eae,16,50),(0x9383b,16,51),(59022,17,54),(0x7d37f,20,54),(0x55292,24,51),(0x2c76b,24,54),(9898,25,40),(0x1b6d2,25,53),(0x263ff,29,36),(0x6783c,29,44),(65541,29,50),(0x403ce,30,51),(0x857e4,31,54),(0x8d3f8,34,36),(0x3bd4f,34,44),(0x1d29d,34,50),(0x13b2c0,34,53),(0x1288d6,35,36),(0x1c5ddf,35,53),(5576,35,57),(0x228d2,35,59),(2573,36,40),(29493,36,43),(0x27ff17,36,44),(0x71ffe,36,50),(0x14a702,36,58),(0x3d202f,36,59),(0xd6390,36,60),(34450,37,59),(21403,38,45),(15939,38,51),(16534,38,56),(0x61a0b,39,50),(93104,40,44),(3251,40,57),(39395,40,59),(744,42,43),(211,42,53),(9160,43,57),(0x43e4b,44,51),(0x7f9d1,44,57),(0x8a599,45,53),(0x18d70f,50,53),(0xe182a,50,54),(0x2239e,50,57),(0x6565c,50,59),(0x248f2,51,53),(0xef4d1,51,54),(0x4734a,51,57),(0x5ae35,51,59),(0xc2415,52,54),(0x1b7926,53,56),(0x34721,53,58),(92868,53,60),(0xe6ad7,54,58),(0xfd264,54,59),(29251,56,59),(0x8a787,59,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(407,![6,-2,-26,15,3,6,-8,-22,-10,5,40,-11,4]),(58379,![0,3,-4,2,2,0,0,-3,0,-1,4,0,2]),(41575,![0,0,3,2,0,0,0,-3,-4,1,-3,2,4]),(315,![2,5,-33,-21,0,1,2,32,35,-7,25,-19,-40]),(74031,![2,1,-2,-4,2,2,-1,0,-4,1,-1,2,-1]),(582,![27,-8,-33,19,11,22,-11,-31,-40,-4,20,14,29]),(148,![17,15,-40,-32,3,7,-3,23,12,-3,2,17,-13]),(1665,![9,40,-32,-3,4,5,0,-32,-5,5,20,15,13]),(3294,![2,-1,1,0,2,1,-1,-1,-2,-3,-4,2,3]),(5516,![27,8,7,-40,-5,-26,15,1,3,-17,5,-14,-4])]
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
theorem conclusion : AffineWireTree.Solves t1352 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1352

namespace W113Vega13.C08.N1353
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1353
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1353.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x1f517,0x1001102111000,[.raw 2 0x1f5f57f 8 0x13b020304013002]⟩,⟨2,0x1b4f4,0x2110010001111,[.raw 2 0x35f7f55 8 0x138020b04013b02]⟩,⟨2,0x2ec82,0x110012000111,[.raw 2 0x35f7fd5 8 0x13002013b020304]⟩,⟨2,0x34a94,0x1000110121100,[.raw 2 0x1fd775f 8 0x131020704013702]⟩,⟨2,33537,0x110012001111,[.raw 2 0x35f7f55 8 0x130020304013b02]⟩,⟨2,0x2417c,0x1000100121100,[.raw 2 0x1fdf75f 37 0x1310201af3701af367d3501963201962c062b01280a1f0a1d3c1b0a19141801820d03f41b]⟩,⟨2,89659,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,81512,0x1010010201110,[.raw 2 0x1df7f57 11 0x12d02192c012b012a1907]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1353.length) := [(2642,0,0),(4134,0,1),(3823,0,2),(3693,0,3),(3922,0,4),(3730,0,5),(4119,0,6),(3611,0,7),(3742,0,8),(2921,0,9),(4255,0,10),(4695,0,11),(4233,0,12),(1890,1,1),(2037,1,2),(4187,1,3),(4378,1,4),(4404,1,5),(3351,1,6),(4605,1,7),(3782,1,8),(4997,1,9),(4485,1,10),(3265,1,11),(3993,1,12),(0x302c5,1,54),(2642,2,2),(3906,2,3),(3803,2,4),(4326,2,5),(3618,2,6),(5374,2,7),(3929,2,8),(4450,2,9),(1913,2,10),(3503,2,11),(3588,2,12),(2422,3,3),(3659,3,4),(3892,3,5),(4236,3,6),(3300,3,7),(3931,3,8),(2848,3,9),(4941,3,10),(4385,3,11),(4152,3,12),(0x8c224,3,36),(0x17d1cc,3,51),(0x74273,3,53),(0x9a9cc,3,59),(1373,4,4),(4394,4,5),(4355,4,6),(3887,4,7),(3967,4,8),(3794,4,9),(4983,4,10),(4587,4,11),(4429,4,12),(1610,5,5),(4143,5,6),(3097,5,7),(4334,5,8),(3798,5,9),(4048,5,10),(3876,5,11),(3463,5,12),(1751,6,6),(4420,6,7),(3739,6,8),(4326,6,9),(3340,6,10),(3720,6,11),(3994,6,12),(1851,7,7),(4541,7,8),(3518,7,9),(3060,7,10),(3934,7,11),(3272,7,12),(0x92d46,7,56),(1919,8,8),(4054,8,9),(3504,8,10),(3572,8,11),(4014,8,12),(2361,9,9),(3902,9,10),(3436,9,11),(3565,9,12),(2663,10,10),(3900,10,11),(4644,10,12),(2036,11,11),(3808,11,12),(1725,12,12),(5069,13,25),(36773,13,39),(0x8dfe8,13,56),(88073,13,58),(0x3f44a,14,36),(0x28b79,14,51),(0x8dea9,14,54),(17877,16,43),(0x876f6,16,46),(11204,16,50),(0x33fbe,16,54),(0x19cfe,17,54),(0x95d54,20,54),(0x1e979,20,59),(0x20376,24,36),(0x26c49,24,51),(0x5dac0,24,54),(95628,25,37),(3936,25,38),(98264,25,51),(0x1e63f,25,53),(0x26705,25,59),(0x314ba,27,54),(68938,29,36),(0x52495,29,44),(0x263b6,29,56),(29771,29,57),(18564,30,54),(0x1e4f9,31,36),(0x3611a,31,51),(97854,31,54),(0x847c6,33,54),(8304,34,43),(0x46227,34,50),(0x55e3b,34,53),(0x31dc3,34,59),(0x23bb9e,35,53),(2753,36,38),(0xbdf67,36,44),(0x1dd583,36,50),(0x1bee95,36,58),(27779,37,50),(0xe6b94,37,56),(12842,38,56),(0x1d887,39,59),(90667,40,44),(2214,40,46),(364,42,43),(15557,45,59),(0x5fb6b,46,51),(0xcb66b,46,53),(0x46909,46,54),(7778,46,56),(0x356d4,50,51),(0x17caad,50,53),(0xd97df,50,56),(39091,51,54),(7164,51,56),(0x261700,53,56),(0x59aa8,53,58),(0xc9531,54,56),(0x1a7e0c,57,59),(95876,58,59),(34936,59,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(12657,![0,3,-4,1,1,0,-1,-1,1,0,4,0,1]),(942,![1,25,-40,14,8,-5,-5,-12,9,-2,38,-3,6]),(84,![40,-31,-6,32,11,-13,-7,8,5,-39,-2,14,-7]),(125,![10,2,-20,12,18,10,-3,-40,-34,-10,26,13,22]),(41,![25,-40,-23,3,-8,27,-12,34,-21,7,-5,-3,2]),(0x1deff,![2,1,-4,0,1,1,-1,0,-1,0,2,1,-1]),(265,![2,-32,-4,-1,-8,-1,-1,40,18,1,7,-23,-26]),(1051,![16,17,14,-19,-9,-34,26,-22,22,-26,23,10,-40]),(1576,![2,-10,0,40,8,-6,-5,-10,19,-8,-5,7,-2]),(12095,![1,-3,1,-1,0,1,2,3,-1,-3,-4,2,1]),(0x22670,![1,0,0,4,1,0,-1,-4,-3,0,0,2,4]),(2887,![40,20,-36,-23,12,-10,12,-6,-10,-4,3,25,-15]),(286,![22,-30,-20,40,15,-19,-19,19,31,3,-9,2,-12])]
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
theorem conclusion : AffineWireTree.Solves t1353 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1353

namespace W113Vega13.C08.N1355
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1355
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1355.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0xb41ea246b0ff16105072,0x1010010002111,[.raw 2 0x1df7fd5 6 0x13802012c02]⟩,⟨2,0xe313d85d7b16b0b5922,0x1010012000111,[.raw 2 0x1df7fd5 8 0x132020c04012c02]⟩,⟨2,0x30fee577de89ea0424ca,0x1012010000111,[.raw 2 0x1df7fd5 6 0x12f02012c02]⟩,⟨2,0x12f0bffb0ef824c38f18,0x110011000211,[.raw 2 0x35f5ff5 10 0x130020131012f012c06]⟩,⟨2,0x1bc25a62ff046aed2dd6,0x1010010001112,[.raw 2 0x1df7f57 11 0x13802192c012b012a1907]⟩,⟨2,0x2fc3e3aafaf92d513896,0x1100100111200,[.raw 2 0x17df57f 12 0x12e020c040132012f012c06]⟩,⟨2,0x1c598ebca5f36f725b36,0x1000100121100,[.raw 2 0x1fdf75f 27 0x13102193b323719361932192c012b01280a1b0a190a18140d6417]⟩,⟨2,0x216e99e0cae5d0ba861a,0x1000100111200,[.raw 2 0x1fdf57f 25 0x131020537193619320f2f2d2c012b0c1b02180216160e5015]⟩,⟨2,0x424fdf7624a757441406,0x2000100111100,[.raw 2 0x3fdf55f 10 0x13102013a012f012c06]⟩,⟨2,0x9fdeb88d34df1a048f6,0x2010010001111,[.raw 2 0x3df7f55 12 0x13802013a0133012f022c08]⟩,⟨2,0x50c83d853e5a65c4cd8e,0x200100111100,[.raw 2 0x3fdf55f 10 0x12e02013a012f012c06]⟩,⟨2,0x2327d360da62cfa4370c,0x1010010201110,[.raw 2 0x1df7f57 11 0x12d02192c012b012a1907]⟩,⟨2,0x1dcc7831680373ce956,0x1000110120100,[.raw 2 0x1fd77df 29 0x143b143a2d330f3205300f2e012b1425021e0819121841170137020304]⟩,⟨2,0x8ea6f6f6e8e617d4ba5c,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0x1161a25595f828e06110,0x111011020011,[.raw 2 0x3575ff5 27 0x193b323719361932192c012b01280a1b0a190a18140d6417013102]⟩,⟨2,0x6b707804612eea7c010,0x111001020011,[.raw 2 0x357dff5 21 0x13702193a1e31012b021f0a1e02191618020f3c11]⟩,⟨2,0x11ab038b59e712457c04,0x111001021011,[.raw 2 0x357df75 29 0x137020304143b143a2d330f3205300f2e012b1425021e081912184117]⟩,⟨2,0x59e3a933b907b9fb718a,0x110110001120,[.raw 2 0x35d7f5f 8 0x13b020134022304]⟩,⟨2,0x6f43ea9d1b8c2d9e402,0x110110021100,[.raw 2 0x35d7f5f 13 0x193b012b012619070134022304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1355.length) := [(0xdda743be1dba6be1b98,3,40),(0x756e78760b792051fd5c,13,25),(0x86abd844d7f968db8ac4,13,52),(0x128a7701087b0134b5ea0,13,56),(0x2b9c43a592eb082bea26,13,57),(0x6c083137127b1004defc,14,52),(0x3c82ebf7fe642fab4a0c,14,56),(0xbb0207dd84f155143d7c,14,58),(0xad5c4cf09e3c8d827dbe,16,59),(0x4ac730337f8eb0463622,17,52),(0xc4581feb263803533cbe,17,58),(0xd68c2294b4ef63d1f02,18,58),(0x84dd81ee8828ddc4701e,19,51),(0x8a3b51264f626a2f6986,19,58),(0x1df9f55fa2be773465ec2,20,45),(0x24ed7fae11c4220bc4ae8,20,50),(0x13784b319ab8310131dfc,20,53),(0x7fd9587892e9faf0fc20,20,54),(0x54bd5050853bb5286f1c,20,59),(0x7182b7df017a3b90321e,21,50),(0x7a9c83986fcec026d77a,22,55),(0x1c975dac350ba49f44e2,23,59),(0x334a774ca76517f2c618,24,45),(0xb4414b108e9c8862c3c0,24,49),(0x165fd3140b0948bf5b512,24,56),(0xc215fd0a6614e2c994,25,38),(0xbdcacf6330838a6675de,25,51),(0x35b95f071c93d867237e,25,52),(0x22c53951189bce41740a,25,55),(0x4093b426cfe89b065eb6,26,58),(0x34ad5e09a6b86fb73dc0,27,50),(0x47b46941fcf5953fc6ac,27,56),(0xdb7060a7ef7c2b1a8524,28,50),(0x39110b8c7af844fd01bc,29,29),(0xf3d8d6dd86b638fc7ab4,29,39),(0xab8cdb46aee432b794c,29,43),(0x9e58753e72218b6c5362,29,54),(0x11a12031003e7fee3772,30,50),(0xb5971c75910613efc318,30,51),(0x18da4e26915afa8f774e2,31,58),(0x19515115e8cc30e30100,31,59),(0x13aae3b296d6c8ad53d08,32,59),(0x94198d92a681ecbf3fa,33,44),(0xf0446f89f6c41f7d35e4,33,59),(0xa79651c2b2ded9a50e2,34,40),(0x2261f1256b3e57931552,34,43),(0x17ccbad8aec988f7661a,35,43),(0x96ea0f700968cc057f,38,39),(0x57d8b1ac0ee98631950e,38,44),(0xb7453028a97e50c4fa4,38,50),(0x5b7eba33380d7d14444,38,54),(0x124d99bc380f52a2dba,38,59),(0x5f6eeec39e935231dee,39,40),(0x26f136a5ff8fdbfb9cc6,39,43),(0x2fff6cc44ca56832475,40,43),(0x3cdfffd3e61fa4432c69,40,44),(0xd0079e64459a2dd947b,40,50),(0x1ca91cc58d383e33c1ff,40,59),(0xd0898d45cd000402eaf,41,44),(0xffeb9b7243a55fb7da8,41,45),(0xa2f5250a118f42323ca,41,50),(0x134855d7975d547f4dd9,42,44),(0x6eb2a553e4a247fbe5,43,43),(0x1f0cf1cd5d230c352187,43,44),(0x205c29a9215d0ae4b268,43,45),(0x1738c3b31d7bbce184f,43,52),(0x543268cbfc60c3a90ac,43,56),(0x504f54305ec4ec5586f4,43,58),(0x279296bf6be2d9639e05c,45,54),(0x2012a078d5047f2f61f7a,46,49),(0xe78af42407eb42deb609,46,51),(0x30c028f6a521d7822642c,46,52),(0x3a53cf14a5ed92852aef,53,53)]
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
theorem conclusion : AffineWireTree.Solves t1355 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1355

namespace W113Vega13.C08.N1356
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1356
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1356.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,40870,0x1001100111200,[.raw 2 0x1f5f57f 10 0x131012f012c06013002]⟩,⟨2,3313,0x101102111000,[.raw 2 0x375f57f 29 0x12c020a3b6e3a69383234373301aa320226101504141611020e028e17]⟩,⟨2,2596,0x1000100110200,[.raw 2 0x1fdf5ff 28 0x133020537193619320f2f2d2c012b0c1b02180216160e01a0035017]⟩,⟨2,0x44807,0x1000100111200,[.raw 2 0x1fdf57f 25 0x131020537193619320f2f2d2c012b0c1b02180216160e5015]⟩,⟨2,0x1f4de,0x1210010000111,[.raw 2 0x1df7fd5 10 0x13a012f012e06012c02]⟩,⟨2,157,0x1010010002111,[.raw 2 0x1df7fd5 6 0x13802012c02]⟩,⟨2,4375,0x1010010001112,[.raw 2 0x1df7f57 11 0x13802192c012b012a1907]⟩,⟨2,0x1959b,0x1012010000111,[.raw 2 0x1df7fd5 6 0x12f02012c02]⟩,⟨2,0x294b9,0x110110201110,[.raw 2 0x35d7f57 24 0x19393236192e012b012832270a1e141b1410019613013b02]⟩,⟨2,80118,0x1000110121100,[.raw 2 0x1fd775f 21 0x193a1e31012b021f0a1e02191618020f3c11013702]⟩,⟨2,90870,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,94892,0x1101001210001,[.raw 2 0x177ddfd 8 0x13b020b04012702]⟩,⟨2,1025,0x111001020011,[.raw 2 0x357dff5 21 0x13702193a1e31012b021f0a1e02191618020f3c11]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1356.length) := [(3507,0,0),(6655,0,1),(5502,0,2),(6789,0,3),(7653,0,4),(6459,0,5),(5544,0,6),(6666,0,7),(7133,0,8),(6947,0,9),(6846,0,10),(6375,0,11),(7402,0,12),(3437,1,1),(7069,1,2),(6634,1,3),(6488,1,4),(6850,1,5),(7135,1,6),(6449,1,7),(6146,1,8),(6976,1,9),(6363,1,10),(6662,1,11),(6803,1,12),(3475,2,2),(6625,2,3),(6167,2,4),(7702,2,5),(6855,2,6),(7372,2,7),(6003,2,8),(7403,2,9),(6468,2,10),(6531,2,11),(6944,2,12),(3329,3,3),(6776,3,4),(6661,3,5),(6680,3,6),(6647,3,7),(6650,3,8),(6642,3,9),(6669,3,10),(6696,3,11),(6627,3,12),(3750,4,4),(6185,4,5),(6136,4,6),(6019,4,7),(6772,4,8),(6738,4,9),(6533,4,10),(6514,4,11),(7101,4,12),(3168,5,5),(7382,5,6),(6152,5,7),(6983,5,8),(5813,5,9),(6723,5,10),(7264,5,11),(6046,5,12),(3456,6,6),(7401,6,7),(6300,6,8),(6916,6,9),(6650,6,10),(6733,6,11),(6879,6,12),(3384,7,7),(7413,7,8),(5569,7,9),(7180,7,10),(7289,7,11),(5662,7,12),(3232,8,8),(7308,8,9),(6845,8,10),(6098,8,11),(6539,8,12),(2706,9,9),(6893,9,10),(7566,9,11),(6175,9,12),(3535,10,10),(6407,10,11),(6162,10,12),(3004,11,11),(7051,11,12),(0x9812b,11,44),(3587,12,12),(0x9a0fb,13,56),(0x2f5ba,14,58),(0x23498,15,44),(0x58399,15,56),(0x2c94a,18,44),(13847,20,43),(16634,20,46),(0x1edb3,20,50),(0x4d40e,20,54),(0x30df0,21,56),(61208,22,56),(0x260e7,24,34),(7260,24,44),(0x9d0de,24,45),(0xf95ba,24,49),(0x2040a,24,51),(0x200b5,24,58),(0x2bfc9,24,59),(0x2c4a9,25,58),(0x3c5fc,27,44),(0x6a43f,28,44),(59590,29,34),(89115,29,44),(0x8d370,29,45),(0x34bfc,29,46),(0x1c07a,29,54),(78069,31,49),(33627,31,56),(19705,32,52),(0x1d320,32,53),(27799,32,57),(41640,34,50),(0xaec04,34,55),(0x91c25,35,53),(0xe046e,35,58),(0xd5240,36,46),(81348,36,50),(0xc5756,36,54),(0x1d889a,36,55),(11245,38,44),(29366,38,57),(0x9c8e6,39,55),(28207,40,46),(85375,40,50),(48,40,52),(26821,40,56),(0x210ba,43,44),(13640,43,49),(59167,43,51),(8054,43,52),(5910,43,53),(5786,43,57),(14911,43,58),(0x9788a,44,46),(0x162a41,45,46),(0xa2b08,45,53),(0x50f9e,45,54),(0x27aad,46,49),(0x1d6358,46,58),(0x12821e,50,51),(0x157926,50,56),(0xc6550,51,54),(0x2a3d9,52,59),(0x4db10,53,59),(0x16805f,54,56),(0x3bff1,54,57),(0x27202,56,58),(0x87c42,58,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(375,![23,-6,34,0,-5,-35,23,-40,22,-38,1,21,-23]),(859,![7,-12,-25,0,8,-14,-24,17,40,-9,34,-8,-29]),(30089,![1,-4,0,0,-2,0,2,4,0,-1,-1,1,0]),(59,![12,-40,0,0,-22,5,19,39,-1,-15,-15,11,1]),(2934,![40,-12,-38,0,31,-12,-6,-4,-13,8,-15,-10,28]),(2146,![14,1,3,0,4,-11,-4,-20,0,-31,2,40,-2]),(33316,![4,-4,1,0,-3,-1,-2,1,2,3,2,1,-4]),(1228,![29,-21,-1,0,-4,12,20,6,-40,25,-27,-13,15]),(630,![38,-7,-11,0,34,-24,-28,-40,7,-6,-7,7,17])]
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
theorem conclusion : AffineWireTree.Solves t1356 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1356

namespace W113Vega13.C08.N1361
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1361
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1361.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0x9d964c1bd3894a5f38463e,0x1000100111200,[.raw 2 0x1fdf57f 19 0x13102053905370536052c041b021a040e140f]⟩,⟨2,0xd048ebacee1575100bca3a,0x100100111200,[.raw 2 0x37df57f 27 0x12e020a39053805371e341932012602190a16041402110e0e4617]⟩,⟨2,0xbba374f0dc014f9e12c8ee,0x100100121100,[.raw 2 0x37df75f 25 0x12e0205391938053705350534052d01260a1d0a19020d2315]⟩,⟨2,0x12c4cf0047feab6992b4f2,0x1010010002111,[.raw 2 0x1df7fd5 6 0x13802012c02]⟩,⟨2,0x16a2ea12a3fb6d64f202d36,0x1012010000111,[.raw 2 0x1df7fd5 6 0x12f02012c02]⟩,⟨2,0xa3ae1567c00afd701a85b2,0x1210010000111,[.raw 2 0x1df7fd5 10 0x13c0138013706012c02]⟩,⟨2,0x18b889ff0e29e7139bc4fe,0x1000110101120,[.raw 2 0x1fd775f 6 0x13d02013702]⟩,⟨2,0xcd6ebd06acef9051593c0,0x1110010000211,[.raw 2 0x15f7ff5 16 0x13c013801370601320131012f022c08]⟩,⟨2,0x4f7d547ad948ee337b5446,0x1010010001112,[.raw 2 0x1df7f57 11 0x13802192c012b012a1907]⟩,⟨2,0x627cf67487cb6397c630ac,0x1000110120100,[.raw 2 0x1fd77df 31 0x193d7d3c193964350293336432062b01293c1e46183c0d03a9170137020304]⟩,⟨2,0xf7ee7fb5a4acf5b7e82ed2,0x1000110121100,[.raw 2 0x1fd775f 11 0x193d012b01261907013702]⟩,⟨2,0x2170c9452219917f7676a8,0x1110010000112,[.raw 2 0x15f7fd7 18 0x13c013801370601390134012c022202030a]⟩,⟨2,0x12f0ef80da05e923e4f4af2,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0x69b20c2b44dadf4e1dda4e,0x1200110101100,[.raw 2 0x1fd775f 8 0x13c020304013702]⟩,⟨2,0x980b9f97260aa6facce38e,0x1010010201110,[.raw 2 0x1df7f57 11 0x12d02192c012b012a1907]⟩,⟨2,0x2fbb5b63a010be8fcdd0e0,0x101101010201,[.raw 2 0x375ddfd 29 0x143c283a28391433282f142e282c012b081d021b0a11080e4119012d02]⟩,⟨2,0x509371194c2c5a4ac5d268,0x1000120101110,[.raw 2 0x1fdf757 33 0x13d0201963b01af390196377d366435322f322e192c04280126321d0a1802ac19]⟩,⟨2,0x281b820bc313ce953df8e0,0x111011020011,[.raw 2 0x3575ff5 39 0x2ac3a03db3906873601af2c062b0628052602b61d3c1b3c1a781901821802fc0d0af81b013102]⟩,⟨2,0x23500730a49ec88f8e305a,0x111011021011,[.raw 2 0x3575f75 36 0x89a3a03c23903f43806873706873603f43564320d281626141a5a196e0d0aad19013302]⟩,⟨2,0x97a230e40ed044ac5ae,0x1011011020011,[.raw 2 0x1d75ff5 25 0x5391938053705350534052d01260a1d0a19020d2315012e02]⟩,⟨2,0xcb663de3510a38a9151ec8,0x1000110101210,[.raw 2 0x1fd7777 16 0x13d0201390137012f012e012c020c0c]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1361.length) := [(0x6063d98bdd07a0a3479530,3,40),(0xb8462409885f86d917917e,13,45),(0x3f3338f832e3e0bda19322,13,54),(0x3a950385c540b5bb30f459c,13,56),(0x27157f1882968fb959792cc,14,49),(0x70f4b441edae87ef08ac90,14,56),(0x2005a349e2eeadc7916b554,14,59),(0xa58f334b592adbbb4dbdda,15,56),(0xf52cca3147b3b31debb042,15,57),(0x2dbc6628280e73fb3001966,16,54),(0xaa5eba88101d45165efd38,16,56),(0x22815fd0000599974237a22,16,57),(0x2a91946d33ca3c3abfd308,16,61),(0x17fe7ea96b8bfb4448adeea,17,59),(0x1b5caf62325d807bf469032,17,61),(0x351a6a3c232dfe6968e27e0,18,58),(0x79f9e600bdfae49aa00914,18,59),(0x10f4dd26b4780d23d4dea54,19,60),(0xb0fdaeff220a6f11306e70,20,20),(0x333a9325e8aedbe432bbed0,20,57),(0x2dbcc2f9d3a4953641d01c,22,22),(0x1163b1259f3442216146d0,22,53),(0x34caab4c15a3a64385980f2,24,44),(0x7d3d1ec7fae78445d7cd012,24,45),(0x14fab5b7fe9bcd51de938e0,24,57),(0x31f11a233fc95059de8ab0,25,25),(0x101e34026e3c7902b5c1274,25,35),(0x141cf400bf34c309a93b7d8,25,45),(0x3b5e5ca958513c019d49ba,25,60),(0xf39b4edf1738a66322e54,25,61),(0x1629b8763a1cc59d749db6,26,56),(0x7515fbd539d0ff410bc442,26,61),(0x30c0d2b68a65ba5ec30b3a,27,44),(0x87e8543e02be10fd084b44,27,49),(0x240c427344709aab9d69162,27,57),(0x2843a64a5db7097e4f0887a,28,57),(0x20ee01c52669dbc4409b348,29,29),(0x25ef956d48b23bede54b2,29,43),(0x55da304a354eb81f15ac5c4,29,44),(0x3284207eb0b83781f029bf4,29,45),(0x4665caf625589684a14b95e,29,54),(0x10d9554309e76a11ba51a1e,30,61),(0x22e1e01a2d40e79693eb37e,31,46),(0x44e9ad5bd5bff1a700de6,34,43),(0xb5999bef42c43e0c16e668a,34,53),(0xa9dfcfff845fdc9d1df47c,35,40),(0x296cac0fa00a15f383868c,35,42),(0xaba7f66de46c25741b5736,36,43),(0x3ef519a6cc3b3c8ac47f8dc,36,54),(0x4b2f90b0beed1b47852aee,38,46),(0x3fc82a800f42f8af6a7316,38,54),(0x1a30a410b1df4f93355e8,38,57),(0x9ab544db2b765b64fe88f1,38,61),(0x3b4c6f845e3d3a0ac910f,40,43),(0x936320b2bbe38ed5d78863,40,44),(0x4def235ef54697baa056d4,40,57),(0x27851276acb7cddcb5cacc,40,58),(0x1011d42721adcf53a26c,42,56),(0x37e54d886bb6cce4c358ae,42,57),(0x3c6531c0b35d150b466530,42,61),(0x2f2890026a3d505378c645,43,45),(0x51918330d38f15c9bf8de3,43,53),(0x9d502c1b7c74c5dcbd7fb3,45,47),(0x387d6f759bdf4c8c11dc375,46,49),(0x7f2ef1fb17ddf80b264ec81,46,51),(0x1e7241e47298f2654c45563,49,58),(0x9f655bf49a849f0c0babf6,51,54),(0xa8c1a6916fdade8b0484034,54,56),(0x3d7cb724c5d1545a66993df,58,60),(0x3e58caffd43d51a3fb3147a,59,59),(0x2399577402bc0ac73b623e6,59,60)]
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
theorem conclusion : AffineWireTree.Solves t1361 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1361

namespace W113Vega13.C08.N1362
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1362
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1362.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 23 → CachedRows.Data := ![⟨2,0x44448ce2425fb1fbbe144,0x101102111000,[.raw 2 0x375f57f 8 0x12c020132020c04]⟩,⟨2,0x1a47d299d7bfe756679588,0x10110201110,[.raw 2 0x3dd7f57 14 0x12702013d013c0134022302030a]⟩,⟨2,0x98b910187d4988e9a01a30,0x20110101110,[.raw 2 0x3fd7757 8 0x12702013d020c04]⟩,⟨2,0x2c89a2530a0b5466947fd4,0x1020110100110,[.raw 2 0x1fd77d7 25 0xa3c193319320f2d01290a24041d0c1406103c13013d020304]⟩,⟨2,0x3327f567aee066c857b744,0x1020110101110,[.raw 2 0x1fd7757 19 0x19381931052d01290a240a1e0c143c0f013d02]⟩,⟨2,0x1f4758682f407293ef9278,0x1110010000112,[.raw 2 0x15f7fd7 18 0x13c013801370601390134012c022202030a]⟩,⟨2,0xadfa8006f3f44b6941ca48,0x1010010020111,[.raw 2 0x1df7fd5 27 0xf380a3619330f32052f012b04210418041402100e0d2d17012c02]⟩,⟨2,0xcb62b3ba92c2f8c8339540,0x1012010000111,[.raw 2 0x1df7fd5 6 0x12f02012c02]⟩,⟨2,0x3ee064967de697a31b75c,0x1210010000111,[.raw 2 0x1df7fd5 10 0x13c0138013706012c02]⟩,⟨2,0x2aed1709cdc56686ddd16c,0x10210101110,[.raw 2 0x3df7757 12 0x12702013d013c0134020308]⟩,⟨2,0x17092d100ad5b3683bf0c8,0x110110200100,[.raw 2 0x35d7fdf 14 0x13d013c01270601340223020306]⟩,⟨2,0xde55af57f02f5bdce3d69c,0x110110201100,[.raw 2 0x35d7f5f 31 0x53d0a3c0f3905360535052e052c0a22041d021404101e0314190134022304]⟩,⟨2,0x4a3fabcab1032029afdffc,0x2010010001111,[.raw 2 0x3df7f55 14 0x13802013d013c0134012d012c0a]⟩,⟨2,0xfafb8b138d862740f7095c,0x1000110121100,[.raw 2 0x1fd775f 31 0x143b05390f380f350a332331012b0a24101e02190e180410020d4b1b013702]⟩,⟨2,0x473222b012f9250cd27ac,0x1000110121110,[.raw 2 0x1fd7757 23 0xa3a0a38053605350f33041e02190218020d0f13013d02]⟩,⟨2,0x2ce1f03e5b92962d7fdb9c,0x110011000211,[.raw 2 0x35f5ff5 10 0x130020131012f012c06]⟩,⟨2,0xa0e68327be913426c99f6c,0x100100121100,[.raw 2 0x37df75f 25 0x12e0205391938053705350534052d01260a1d0a19020d2315]⟩,⟨2,0xc5c99d6dc5abb7d27f61a8,0x1000100111200,[.raw 2 0x1fdf57f 19 0x13102053905370536052c041b021a040e140f]⟩,⟨2,0xc98bc6e9a05b7c6a223a9c,0x120101010001,[.raw 2 0x37dddfd 12 0x13d022404012f012d012c06]⟩,⟨2,0xc7f1db724bbc85f2d112b0,0x1101201010001,[.raw 2 0x177ddfd 12 0x13d013c0134020308012702]⟩,⟨2,0x5dd6ade00cea7067751b48,0x121101010001,[.raw 2 0x375ddfd 27 0x233d053c053919310128021f101d081b0218021402124117012d02]⟩,⟨2,0xf3975512149a2189ca6c,0x110012000101,[.raw 2 0x35f7fdd 19 0x13d013c013901300203020b0134012d012c06]⟩,⟨2,0x70d253d083278ecb844bdc,0x111011021011,[.raw 2 0x3575f75 36 0x89a3a03c23903f43806873706873603f43564320d281626141a5a196e0d0aad19013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1362.length) := [(0xa3bd5c9bd166f1c67a911c,3,40),(0x80a8b9d0cbcf2014d2dc20,3,43),(0x21266b3da916b414e525f90,13,56),(0x4f5767d41783f9617210874,14,56),(0x3f1e85e92ea5eae7dcc0e4,15,57),(0x1ac42d6b150172c19a355b4,16,50),(0x5f00fabb606902621f3b598,16,54),(0xe7491eb8e0a31ef067f98,16,57),(0x15306c3d305e3937433348,17,17),(0x4b05ca7ff8581c11d673d1c,17,52),(0x2aeafaaa2647dcbfd2e7648,17,56),(0x215921e2e031aa2a6a33688,17,58),(0x54ab99a0e17406674d8ffac,17,60),(0x2567dacf377c02a6616940,18,25),(0x5e4550c8b7ce69aa2c5e50,18,58),(0xa22bb952644231feb3320,18,59),(0xed34aa86d3926acb371320,19,60),(0x8c8c46db078b44290b20b0,20,20),(0xff0bba773613f4e5f0f1c,20,54),(0x2072f617267ffd87aee74e4,20,57),(0x61cfa921a419f2c08c9020,22,25),(0x1445772a4c88463fd66640,22,35),(0x7e55e35b6f6208dce91b7c,22,57),(0xcb9e4e4a7d485504779d8c,22,60),(0x1ceb56cb94eccec788f0468,23,44),(0x549f0aa5310893ca1ca8e10,24,45),(0xbd9a929915702f3f57e70c,24,51),(0x17131090d2ab15f59903548,25,25),(0x6d096d4d7cc14affc0fe18,25,34),(0xb1c239bcdbc67db2a7cce4,25,49),(0x710aafd6c45bd3e4a133dc,25,53),(0x1146944d311bd6a4952e338,26,57),(0x128c38f84193ceeabe936f8,27,44),(0xb1bf9f6660dd4ecb05ecc,27,45),(0x17cf3aaaa9ae318b5de5f22,27,57),(0xd9d668d50bd1dfcabf3512,28,57),(0x1a3635720c504ea559a42a8,29,29),(0x46d8747490ce70923e7d098,29,36),(0xc6b5a4ea5f470b0a4c184c,29,44),(0x107df3bf1fb9a6366ae92bc,30,50),(0x1414baf9e606eb702b42580,30,51),(0x205db5e3a1f092908e8ddfa,30,57),(0x73641482a08915255378570,31,45),(0x158555779d53b866f363ce8,31,54),(0x229c020132d1a2e3b353c50,31,61),(0x1c96017857c5f7b1f7bac08,32,46),(0xcaea2bac62344882c10810,32,54),(0x4bb7233d9659283e97b47c,32,58),(0xd3eef89057c83ae767b36,33,57),(0xe5f0caba308fec47b3feac,36,43),(0x518a7456dab8a2bd05665e,38,46),(0x4a83a584d7a7a8d5270fb4,38,56),(0x27da70a32f96a6773b875f,38,57),(0x4794479a80b26aad87d8ca,40,44),(0x2882d4195d95fab7a9b2a6,40,54),(0x6333946b210bc8ddcf5c06,41,56),(0x2d07816eaf6835495c33c3,41,57),(0xb2601dc19db4c025e71b8,42,57),(0x272309a2cce6272d9e4c,43,43),(0x148298ace5dfd22a546430,43,45),(0x253802ed59574d2548862a,43,53),(0x8610492e7c6701e6ccd94a,43,56),(0x485bc61043440ffed390e,43,59),(0x3086cddfdb77d7bb0b199a,43,60),(0x242fad17d0136c9be24e20,43,61),(0x6679545d59d99e04b97a186,52,54),(0x34da954c4b9f59819d2087e,53,61),(0x319db068debfe2d3f44a6,58,61),(0x494a946655343b68a7601e0,59,61)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t1362 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1362

namespace W113Vega13.C08.N1364
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1364
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1364.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0x35b9935253d73ce23922f8,0x101102111000,[.raw 2 0x375f57f 8 0x12c020132020c04]⟩,⟨2,0x41f5cc528422b6ed12d3d2,0x1100100111200,[.raw 2 0x17df57f 12 0x12e020c040132012f012c06]⟩,⟨2,0xd3938fbdbbd42ce655a98,0x1110010001211,[.raw 2 0x15f7f75 23 0x138020b040a3d053905330a2c021d02190214040e0a11]⟩,⟨2,0x6cd1e6d82b1d4368e6b2b0,0x1020110101100,[.raw 2 0x1fd775f 10 0x13d0138012506013702]⟩,⟨2,0x3269b2a158000c12283fb4,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0x1a614e1813652ddedeea34,0x1001101010021,[.raw 2 0x1f5ddfd 6 0x13402013602]⟩,⟨2,0x1e99ffc11939a1db8e5488,0x1110010001112,[.raw 2 0x15f7f57 14 0x138020b0401390134012c022208]⟩,⟨2,0x21206cf4bf1377555cf7a,0x1101210001,[.raw 2 0x3f5ddfd 14 0x1390134012c0222080136020c04]⟩,⟨2,0x152ba9730f93192d481688,0x1001101210001,[.raw 2 0x1f5ddfd 17 0x5390533021d0219021404120a0d013602]⟩,⟨2,0x72021891014e7fbbf10f6,0x1100100120100,[.raw 2 0x17df7df 36 0x133020b0402a23c50396436019135142c012b381f021e061d0a1b20192018320d02de1b]⟩,⟨2,0xc443abb844eac879d5808,0x1101110002,[.raw 2 0x3f5d5ff 14 0x1390134012c0222080138020b04]⟩,⟨2,0xe365ae83ba306f9374e1e,0x110011000211,[.raw 2 0x35f5ff5 10 0x130020131012f012c06]⟩,⟨2,0x1472c7196a7d81f1cf3970,0x1010010201110,[.raw 2 0x1df7f57 11 0x12d02192c012b012a1907]⟩,⟨2,0x166d7225d4008a6321027c,0x10012000111,[.raw 2 0x3df7fd5 8 0x13202012c020c04]⟩,⟨2,0x34026db6cebcdb41c10b30,0x1000110121100,[.raw 2 0x1fd775f 31 0x143b05390f380f350a332331012b0a24101e02190e180410020d4b1b013702]⟩,⟨2,0x5b28ccff9a9a3035c6206,0x111011021011,[.raw 2 0x3575f75 36 0x3953c6e3b6e3a039a3601b92c042b0828741f281b221a0219521801c20d06a01b013302]⟩,⟨2,0x1f0f766d3e61ae847a654,0x1111011020011,[.raw 2 0x1575ff5 22 0x22901260a210a1f0a1a0a160a11420d01a511013d02]⟩,⟨2,0xbc2633b807f6293be4472,0x1101011020011,[.raw 2 0x1775ff5 10 0x13b020104013d020a04]⟩,⟨2,0x69cb0c258384b32ddb3c2,0x1101011020001,[.raw 2 0x1775ffd 26 0x13b025f3d5f2d012b0a211420301d0a1a0a1914140a10019115]⟩,⟨2,0x992fb33e5780c54e5a40a,0x1101011021001,[.raw 2 0x1775f7d 33 0x13b0203042d3d6436019b333232322d022b05271620521d021a1419281401cd19]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1364.length) := [(0x1d4596b5f5c9e2f52ac9e2,3,38),(0x3822d03a54c48c12bc422,3,42),(0x5977eb8a4cea57d1fc770c,13,59),(0x11f6e19f14a5bac18bb54a,13,60),(0x4d1bb691afb519e7eaf15c,14,14),(0x9ae4bd898f64e82203f01e,14,56),(0x1d561e0dc7d49e30b370b8,15,45),(0x1f130bfaeb6c1fd4dfbdf6,15,56),(0x3db51042f1530943fd8cda,15,61),(0x11e62b4f87591b3d12da58,16,16),(0x6b493dc7aeb6c9a5fe838,16,45),(0xb834fd310c62abc81c896,16,54),(0x1d02d029bdd1ffee14b364,17,52),(0x2635e95e278d252f672de6,17,56),(0x569bc0d29a75607162a5f4,17,59),(0x18045bfb6f8948bbdc5e02c,17,61),(0x51ebb1927f3271c8698d0,18,18),(0x306f14702b0c592505a468,18,25),(0x2f8f11d35670eb90e02a18,19,36),(0x18241c3fe1601b4706d628,20,20),(0xf4897cc7b6c0fe2f24da20,20,35),(0x44c8f58691fa107019a500,20,45),(0x4a0a294615da93f159f5cc,20,57),(0x1c58c3e72ab0c620560ab8,20,60),(0xbeab24c7aa147251b24ca,21,53),(0x1d1415a8429c442f8c2b0c,22,53),(0x132b1d3c6b83418bf639130,24,45),(0x222ee7440dd114954c73a4,24,51),(0xa6c5d170f9258720224b4,25,25),(0x83ba4fdbf02489577ac78,25,42),(0x79120c6761d096ca760,25,43),(0xa1fd0a5fc78f67cd275a48,25,47),(0x21e2cc783f82c73adf37d6,25,52),(0x67ef4879c056c66d3b4174,25,53),(0xa9a0604c9d4cf6a97129de,27,44),(0x612b7079a783636d697090,27,57),(0x68a37d10512b516c61e0f8,29,29),(0xa7f147d46c26d34b1c374,29,30),(0x30b12959e81992083fe034,29,57),(0x1033f176ece201b796864,29,60),(0x593332237a4ed353cc138,30,31),(0x537727637dc1bad272adcc,30,36),(0x7998c0f41a0eb3898890c8,30,52),(0x72a859b450203e7ae98fc,30,58),(0x2101264b8bf5c6c2a0566,31,44),(0x4c6f429f57b55826838e88,31,46),(0x6d4da7894a10006215024a,31,54),(0x79092f6c30d50024f6648e,32,58),(0x3e106cfc2f8bfb8148b576,33,44),(0xc90a6e8874d7bb4ab410a,33,54),(0x1222b18494c683e25e0fe8,35,40),(0x266499140f04d4b0b258fc4,35,53),(0x1fa9f2152da3570936ed16,36,43),(0x8744d416126588062a0cd,38,45),(0x813c72899c1d2a2de83b2,38,56),(0x118861351b06970dc67825,38,61),(0x16cafd1d1b5c9532e7f1cc,40,44),(0xbfd243d2e168744c750b8,40,57),(0x3f1bf3e41473550c3405a,41,57),(0x24841cb418afd34b558af1,41,61),(0x74e8a3ad4fc29cd3950e3,42,44),(0x339c84f4bee0cbcc9e4fe,42,52),(0x1655c84e96d7672fe0aa97,42,57),(0x2271edecd95ca0e223ed03,42,61),(0x259de283ed12d7588e882b,43,44),(0xf1c1c8f187974379d9c2,43,53),(0x3820771a45749be75d3dc0,43,56),(0xfd143af5731cf3b79b1db,43,59),(0x141c3183a1ceb5ce55ad37,43,61),(0x88072b5388374ccfe849f7,53,60),(0x75e847fe393a4d22a3a5bb,54,56),(0x99f5de4d5746f1d9f4aac7,59,59)]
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
theorem conclusion : AffineWireTree.Solves t1364 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1364

namespace W113Vega13.C08.N1366
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1366
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1366.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x7e5033187ac82918,0x1101102111000,[.raw 2 0x175f57f 8 0x12c020c04013202]⟩,⟨2,0x2138971e4e89023a0,0x110110201100,[.raw 2 0x35d7f5f 10 0x13e0222040134022304]⟩,⟨2,0x174f86d2c95c9d344,0x1110010001112,[.raw 2 0x15f7f57 16 0x13d0138012e0601390134012c022208]⟩,⟨2,0x1802e800b20b9c72,0x1010010001211,[.raw 2 0x1df7f75 27 0x138020539053705360f33052e0f2c041b02190211020e0a091417]⟩,⟨2,0x668f24ef2b3edd84,0x1010010201110,[.raw 2 0x1df7f57 11 0x12d02192c012b012a1907]⟩,⟨2,0x99bbe191572da3a0,0x1101021010001,[.raw 2 0x177ddfd 6 0x13b02012702]⟩,⟨2,0x31bbf9aa4a40bba4c,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0x8df30a14fa356e00,0x1010012000111,[.raw 2 0x1df7fd5 8 0x132020c04012c02]⟩,⟨2,0x1eaa217ab434f74b8,0x1000100111200,[.raw 2 0x1fdf57f 19 0x13102053905370536052c041b021a040e140f]⟩,⟨2,0x21df4675626e01f0,0x1000100121100,[.raw 2 0x1fdf75f 33 0x131021e3e3c3c233901b9361e355f2c062b0126261d3c1b24190e18700d03901b]⟩,⟨2,0xe43b92113443a768,0x1000110121100,[.raw 2 0x1fd775f 21 0x193e1e31012b021f0c190c180a10020f3c11013702]⟩,⟨2,0x6790a41040520d66,0x1012010000111,[.raw 2 0x1df7fd5 6 0x12f02012c02]⟩,⟨2,0x117b70a37bb5bcccc,0x2000100111100,[.raw 2 0x3fdf55f 6 0x13102013d02]⟩,⟨2,0x33e4c9c17e20a1ac,0x110112001100,[.raw 2 0x35d7f5f 8 0x13e020134022304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1366.length) := [(0x19a979f21a28fdccb4,12,46),(0x5124b5a011b0e04b0,13,56),(0x13c989b28abb8cb22,14,44),(0x737257aa7eaf0c6a,14,52),(0xae813192d1437769c,14,56),(0x152607ca508eb1620,14,57),(0x1a01a60d57869d718,16,46),(0x38185d7d2cc0ae3b8,16,54),(0x149962fce07313f36,17,52),(0x4bc4b7e3435b75c70,17,58),(0x4d9614aa4a83a77f4,18,46),(0x55cb83e8c62677f4,18,54),(0x105509b5fae4a2ba8,18,58),(0x66b3aa6109a2b8fe8,18,59),(0x10a1700c02ed07c10,20,45),(0xe79aa39e5395479c,20,50),(0x3dddd28b0bea55cc,20,54),(0x23c46eeb8eb68ea58,20,60),(0x26038c1e5abf4cf84,22,57),(0xe273c616de1cfc750,24,45),(0x3fb20ae10acccfb84,24,51),(0x6d626c68e23eb430,25,25),(0x44d187cbead2d1fd4,25,52),(0xa3a2f44e5c92111c,26,57),(0x2af53b4c3181721dc,27,44),(0x1946d7a28bcdc6740,27,57),(0x8929e07b32e50cb8,29,29),(0x7a61f086498019c40,29,36),(0x12742a0717eb8fc2c,29,44),(0x3187842a78699b728,29,46),(0x6fd1be671c3568750,29,54),(0x192663c4b9508f068,29,60),(0x359e43fa7f91233fc,29,62),(0x7294a9ef1d2825b8,31,57),(0x16d9f949b279826e0,32,62),(0x2f20da0da782dbf4,33,56),(0xf1f6a14c974227f0,34,36),(0xa905bb5c8e07594dc,35,58),(0x11b555493af326a910,36,36),(0x1668afb3c67e9a20,36,40),(0xcbd213fe8aad4d74,36,43),(0xd81dd0b5cc0d0310,36,54),(0xce4a5090924ed6,40,43),(0xd822780559388e2,40,44),(0x8de796cd040bf8e6,40,46),(0x960e3bf6d9135a50,40,60),(0x1e0f2b5ee60c5e82,41,44),(0xb4ba50ef9cc9bb62,42,44),(0x688ddf489cd35224,42,57),(0x2e50c9bd11e74c4,43,43),(0xac7bd720305a3853,43,44),(0x9f40c870a4ce8d473,44,59),(0xfd7a95b2714b2bb2e,45,53),(0x107a86ac24df22d406,46,56),(0x24a35fce6d9f8cac0,46,61),(0xc51ab709069bdad08,46,62),(0xf235e0539724498c8,49,54),(0x750e19f3efb739034,49,58),(0x1c250692891fb8e8e,49,59),(0x8b6fe8a65050dd74a,49,62),(0x4ccd5101d95bef8ca,51,51),(0x45fff4ee6348af16b,51,52),(0x4921803f4f1b03162,52,52),(0x7200131a39d8b6f7e,53,53),(0xcb2633564206bd650,53,57),(0xae512b09a6f200320,53,60),(0x1db5e11ded042762d,54,56),(0x4de56df5878c2fcd8,54,57),(0xd8b802e7c8dc9e18,55,56),(0x2d310145bc4efb464,56,56),(0x4455932dfc9407a6c,56,60),(0x1efc61814ef337010,56,62),(0x80ed806cef7b4bde,57,58),(0x78e01d8478e32682a,57,59),(0x78e67fca3fd118aaa,57,61),(0x4f70da97f662c7188,59,59),(0x292cdb56b86eef0ca,60,62),(0x67daf9df9264ceba4,62,62)]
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
theorem conclusion : AffineWireTree.Solves t1366 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1366

namespace W113Vega13.C08.N1367
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1367
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1367.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x31922d90d0e7592ae8,0x1101102111000,[.raw 2 0x175f57f 8 0x12c020c04013202]⟩,⟨2,0x1f534eb02f21b3332e,0x1100100111200,[.raw 2 0x17df57f 10 0x12e020c040132020904]⟩,⟨2,0x363a694fe110f8920c,0x101102111000,[.raw 2 0x375f57f 8 0x12c020132020c04]⟩,⟨2,0x1eb1a19d4f4d10bf80,0x111011021011,[.raw 2 0x3575f75 36 0x3953c6e3b6e3a039a3601b92c042b0828741f281b221a0219521801c20d06a01b013302]⟩,⟨2,0x6d944cfb512ef795d2,0x1110010001112,[.raw 2 0x15f7f57 35 0x13d0138012e063c3e053a553919351434192e3c2c012a0f2714240a1d04140812501b]⟩,⟨2,0xb8f1f6c3a833d59a54,0x110011000211,[.raw 2 0x35f5ff5 8 0x130020131020904]⟩,⟨2,0x2462392f38dba92078,0x1211011000011,[.raw 2 0x1d75ff5 6 0x13d02012e02]⟩,⟨2,0x1c1083d132e6203fc2,0x1010010002111,[.raw 2 0x1df7fd5 6 0x13802012c02]⟩,⟨2,0x157c54c38c93fe0aace,0x1000110121100,[.raw 2 0x1fd775f 29 0x143b053914350f323231012b021f0a1e02190c180a10020d4b19013702]⟩,⟨2,0x85ce44ee24c72e4a60,0x1000100111200,[.raw 2 0x1fdf57f 19 0x13102053905370536052c041b021a040e140f]⟩,⟨2,0xd00ea78ac99b401592,0x1001001210001,[.raw 2 0x1f7ddfd 42 0x13e0139012c020c0801c83a04d83602c52e032b08290528048d271e1e1e1c01a01b1e18028e100cc019]⟩,⟨2,0xbd469ed489b9b82c14,0x110110201110,[.raw 2 0x35d7f57 42 0x1c83a04d83602c52e032b08290528048d271e1e1e1c01a01b1e18028e100cc019013e0139012c020c08]⟩,⟨2,0xd5f7065a3a52c191ce,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0x7107787482ba80f584,0x1012010000111,[.raw 2 0x1df7fd5 6 0x12f02012c02]⟩,⟨2,0x5e325c26443e4bb3e,0x1010010201110,[.raw 2 0x1df7f57 11 0x12d02192c012b012a1907]⟩,⟨2,0x41b85cd5703dcae7e4,0x1101021010001,[.raw 2 0x177ddfd 6 0x13b02012702]⟩,⟨2,0x3b75a6cd0b3f3f41ec,0x200100111100,[.raw 2 0x3fdf55f 6 0x12e02013d02]⟩,⟨2,0x229c47ab19456e5ae0,0x2000100111100,[.raw 2 0x3fdf55f 6 0x13102013d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1367.length) := [(0x27c09e197616c87cb8,3,40),(0xf6076d66016d5f89cc,3,43),(0xdf8f9d52ecc325e8fa,13,45),(0x1cb32bab51109da9830,13,56),(0xa122108ed30acd4732,13,62),(0x1caaf9a7cacfa11fe1a,14,49),(0x2b6af9f76338143a8fe,14,56),(0xbee2352afc828af784,15,56),(0x8134cf62c055449900,16,29),(0x45c543a1ec19cf0157a,16,46),(0x394370435e77b6c43bc,16,54),(0x16c98a53e6d7123d6ce,16,56),(0x10d38492f7995b30bf0,16,60),(0x6ea82ce1375aa8eb5a,17,52),(0x2cbcf42c3d180326df6,17,58),(0xad8acbd3bcf15190ec,18,44),(0x253df4a5a888457512,18,46),(0x3399ce77667e548f8e4,18,59),(0x8d28502b2790afd78,19,51),(0x8247e0744dabb0cf70,20,20),(0xe73e9d4b25d7889a58,20,54),(0x5500c101785546e70,22,56),(0x2c5ab9bb53955940914,23,57),(0x1020052eff35305a0b4,23,62),(0x763fb0a0c14be0b424a,24,45),(0xca87ef2461a2bb156a,24,51),(0x33497cd058356642de8,24,53),(0xdcdfbf0638d146e6d2,24,57),(0x576c523ea16fd6f604,24,62),(0x60d51472cc04e4adb2,25,53),(0x4ef8855b138af37d50,25,57),(0x1b30ef4f3b70ba9966,25,59),(0x114117f331087cecce4,25,62),(0x3686bbf1d1eff8657a,27,51),(0xe9c8205ac361bd5cd4,27,57),(0xb4744787c2e7b4f5f4,29,29),(0x5114866de80f8528de4,29,36),(0xfda3f73dda224491c4,29,44),(0xa591e3e4a4a736f37a,29,45),(0x1a184916897f48516b6,29,54),(0xc8b79e716624ff635e,29,60),(0xb42a5e151b42a75d78,29,62),(0xb575e2d6a0fad5c32c,32,36),(0x4f635caa309eb3dbf6,32,58),(0x553dd2471987ce6612,36,40),(0x3b89ac9e7ef62939ca,36,43),(0x36446a63c299d7d44,38,58),(0xbc9aab1dc8871b2b80,39,53),(0x2028a5922ea0e4d158,40,44),(0x45d0a92eb92c593c91,40,46),(0x11f9b652707f110298,40,54),(0x53b9ae3e7e9f63e6c2,40,60),(0x245d215563e121d201,40,62),(0x2426e5a8e79656e79,41,57),(0x7379622c9fe6682f0,41,60),(0x14660596652f8e6e45,41,62),(0x1dd576c8b338c76690,42,44),(0x34edda8f5e725a4b86,42,57),(0xd1e836b137fd7b1be,42,62),(0x2142590bef61bb225,43,56),(0xb6c1b230b560595e4,43,62),(0x2e8e2f65fb69da1c291,46,49),(0x4f7c6dd9d84949d56dc,46,51),(0x7177488dea6dbf7af4,46,52),(0x30d60c7c89a2492a53,49,59),(0x27d80c3980152507701,52,54),(0x37dfa29986fb3ce38a7,52,62),(0xc954bc359099d8bc35,53,54),(0x1bf1efa70460710d41a,53,57),(0x233cf24b5661305fa75,54,56),(0x29647bbb83991caea99,54,60),(0xc25d0af84d92821bf5,57,58),(0x151216aecbb7a833f00,57,59),(0x131f5e3a6f71bc638ef,59,59)]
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
theorem conclusion : AffineWireTree.Solves t1367 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1367

namespace W113Vega13.C08.N1368
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1368
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1368.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 27 → CachedRows.Data := ![⟨2,0x233c93d2b38ff7f8b60f68,0x101102111000,[.raw 2 0x375f57f 8 0x12c020132020c04]⟩,⟨2,0x1d6075d1013c514830f5c,0x1101102111000,[.raw 2 0x175f57f 8 0x12c020c04013202]⟩,⟨2,0x935851626c012f520e4aa,0x1100100111200,[.raw 2 0x17df57f 12 0x12e020c040132012f012c06]⟩,⟨2,0x8c0cc80b438148bf1fab6,0x10110201100,[.raw 2 0x3dd7f5f 16 0x13b01390135020b0801340223020b06]⟩,⟨2,0x86855f2d4e3be716fc77c,0x20110101100,[.raw 2 0x3fd775f 14 0x13b01390135020b080137020c04]⟩,⟨2,0xb560e751b9e2d3daf3490,0x110110201100,[.raw 2 0x35d7f5f 14 0x13b01390135040b080134022304]⟩,⟨2,0x9d90a0757d6a712092226,0x1110010001112,[.raw 2 0x15f7f57 14 0x138020b0401390134012c022208]⟩,⟨2,0xcb56e38809f252c2ac9a,0x1100100110200,[.raw 2 0x17df5ff 14 0x133020b040132012f012c020308]⟩,⟨2,0x2023b483e4dc845cf35c50,0x1000100121100,[.raw 2 0x1fdf75f 39 0x1310202ac3a03db3906873601af2c062b0628052602b61d3c1b3c1a781901821802fc0d0af81b]⟩,⟨2,0x12136225911d6cac5e143c,0x1110010001211,[.raw 2 0x15f7f75 14 0x138020b0401330132012f022c08]⟩,⟨2,0x1ae50c523318e2c657fe92,0x1020110101100,[.raw 2 0x1fd775f 19 0x13b0139023801350131012e0225030f013702]⟩,⟨2,0xc5e5ae9de6f6c79118180,0x100100111200,[.raw 2 0x37df57f 27 0x12e020a39053805371e341932012602190a16041402110e0e4617]⟩,⟨2,0xf3a4f8d5185e63ed63d42,0x1000100110200,[.raw 2 0x1fdf5ff 21 0x13302373a1e391e3601260a160c0e0a090a033c11]⟩,⟨2,0x2c947ef0b1a3b2323b276,0x110011000211,[.raw 2 0x35f5ff5 10 0x130020131012f012c06]⟩,⟨2,0xff1ab1da75c5efb1c7050,0x110011001211,[.raw 2 0x35f5f75 12 0x1300203040133012f012c06]⟩,⟨2,0xbb5140fcaf4501e47f844,0x1000110121100,[.raw 2 0x1fd775f 23 0x53905350a31052e021f021902180210020d0f13013702]⟩,⟨2,0x13f2ba7a0af412904118ba,0x1121001010011,[.raw 2 0x177ddf5 14 0x137020c04013b01390135020b08]⟩,⟨2,0x28957cba5219d7e33b13e,0x1010010200111,[.raw 2 0x1df7fd5 11 0x192d012b012a1907012c02]⟩,⟨2,0x29bb8417c3566520eb3e6,0x1101110002,[.raw 2 0x3f5d5ff 14 0x1390134012c0222080138020b04]⟩,⟨2,0xbb6410c18443514cc2c8e,0x10012000111,[.raw 2 0x3df7fd5 8 0x13202012c020c04]⟩,⟨2,0x417d71d1654124268e812,0x1012010000111,[.raw 2 0x1df7fd5 6 0x12f02012c02]⟩,⟨2,0x152696a4f6d12a8d5449c,0x1010010020111,[.raw 2 0x1df7fd5 27 0xf380a3619330f32052f012b04210418041402100e0d2d17012c02]⟩,⟨2,0x378daff8eab8805146a5e,0x1101201010011,[.raw 2 0x177ddf5 14 0x134020b04013b01390135020b08]⟩,⟨2,0x20732e2827802769bbb08,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0xe2d6c2d3055a863f58fe6,0x1001001210011,[.raw 2 0x1f7ddf5 14 0x134022304013b01390135040b08]⟩,⟨2,0x1adecd80030b7a36ca890,0x1101210001,[.raw 2 0x3f5ddfd 14 0x1390134012c0222080136020c04]⟩,⟨2,0xa93c3284705cf0c191de,0x1001011210001,[.raw 2 0x1f75dfd 32 0x64391933192c032b012a072864236e1928180a1214111e0e02f719013b020b04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1368.length) := [(0x36fe11262d6c66df72690,3,40),(0x337e5a3b4695058fcf2e18,13,56),(0xb4e2d18e13189739bbd0c,14,14),(0xd4306bca536ebfa79dd1e,14,51),(0x26ca31729242c31131ef00,14,52),(0x85ee0f4bf90d50531172a8,14,56),(0x4b7c2cf7ac0702f0a9e24,15,56),(0x2bcc3a7647583ac2c19e0,16,43),(0x55c881d777a7eca9c65200,16,46),(0x10aaff16e71dd52c422502,16,56),(0x50ff0bab1984faeb334ce,16,57),(0x8eb141152a42c04efaae8,16,59),(0x40177d9774a13805b5d4a6,17,51),(0xb84b1d4fdb0b54c14ad54,18,25),(0x55712a677774cee95a4644,18,56),(0x36116de0875317fe8a6782,18,58),(0x4a6209b37563d2092b8e64,19,58),(0x77938b661990afc31153e,20,54),(0x4293b750493b9e8e328e0,22,25),(0x3d6f41aa74af1167abbd84,22,53),(0x217b0c187db1534bba408,24,24),(0x3976a2264fb1534b053a08,24,35),(0x8da3475cc553d432bf2080,24,45),(0x3928480613f2c414092af2,24,51),(0x1f101b77293d8a8286a2ba,24,59),(0x1201694fc392246f7bc950,25,25),(0x45caf0a2c2ced2769aba4,25,42),(0x3270c0fc5e443908286af6,25,52),(0x3f04cdc858b1728c627568,25,53),(0x90f29b99ab9a037fa9462,26,51),(0x4ee7458f07aa67ba072ebe,27,57),(0xe5644fc85253a1044fd78,27,59),(0x49311b938f453ebb071758,28,53),(0x217a4d76300deed43d96bc,29,29),(0x17b2f68d0202bbac72758,29,43),(0x1d64ba0d257b5371d13cde,29,44),(0x1afc43b133fe3c2bbfd646,30,57),(0x822444947b2d096b0c516,30,58),(0x56c113ac92d78af76f86e0,30,59),(0x33c3f59693e4a9da8ce65c,31,54),(0x2892fc0ec57d9959f6a3b4,32,46),(0x14a42dd3cce25a18f22c78,32,56),(0x392ea5230e2a1112bb883a,32,58),(0x696b5e51fdb8e6efffaca,36,40),(0x11a9938de1b02c31d9ca62,36,43),(0x531dc4f41c734128c4ae0,38,44),(0x2777c983cc348389b490c,38,53),(0x7ea32776e68659fa157eb8,39,59),(0x67c34588ad322ff43d90,40,43),(0x9f4ddfee9833d63fb9c15,40,44),(0xd274b631a6b2de64a32ca,40,54),(0x79a996275fa96fd9a9721,40,57),(0x5333a69d9f180eb66c259,40,59),(0x5979c54296a893768ced7,41,57),(0x1bd7a9d6991a4b1d6d95e,42,58),(0xfca88cc1889d5f753d7bd,42,59),(0x1f284e3ff5cf6c017def,43,43),(0x2b9d0d4e498a83ab4002f,43,45),(0x15e4c653732e0a7934029,43,49),(0x4852404cad3df9215a3e8,43,53),(0x421fc00aed4187915e992,43,56),(0x2d90f3a86a71c7b280da8,43,59),(0x5c43218131dd8b200d0c76,52,54),(0x556ac5236b487abb6b8e82,53,55),(0x3d60223ce2ed2e60a884ea,54,56)]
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
theorem conclusion : AffineWireTree.Solves t1368 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1368

namespace W113Vega13.C08.N1369
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1369
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1369.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0xbf861204b72523c064,0x1020110101100,[.raw 2 0x1fd775f 25 0x53a0a39053805350531052c021d0214021204100f15013702]⟩,⟨2,0xd9c783688ee5c0cb12,0x1000100111200,[.raw 2 0x1fdf57f 19 0x13102053905370536052c041b021a040e140f]⟩,⟨2,0x19f5b7dbeb45b107e0,0x1000100121100,[.raw 2 0x1fdf75f 38 0x1310203db39058a367d3503db2c062b0128461f02ca1d3c1b01821a4619501803c20d0baa1b]⟩,⟨2,0xa0d47203c68d238500,0x1001102110000,[.raw 2 0x1f5f5ff 14 0x13a0134012c0601380130012c06]⟩,⟨2,0x405df9bfff43bf86c,0x2001101110000,[.raw 2 0x3f5d5ff 12 0x13a0134012c060138020b04]⟩,⟨2,0x8aea7f411e0571269e,0x110012000111,[.raw 2 0x35f7fd5 12 0x13002013a01380134022c08]⟩,⟨2,0x29dbcde6074875b8c,0x100100111200,[.raw 2 0x37df57f 27 0x12e020a39053805371e341932012602190a16041402110e0e4617]⟩,⟨2,0x5282662106e642e2b6,0x1000110121100,[.raw 2 0x1fd775f 23 0x53905350a31052e021f021902180210020d0f13013702]⟩,⟨2,0x707dfd508a4a7116ee,0x121101010001,[.raw 2 0x375ddfd 23 0x53a053905380535052e052c061d0212020e0a13012d02]⟩,⟨2,0x108cabee9a9e20ffdc,0x2101101010011,[.raw 2 0x375ddf5 12 0x134020b04013a0138012c06]⟩,⟨2,0x4abb5c948de07f8812,0x2110010001111,[.raw 2 0x35f7f55 12 0x138020b04013a0134012c06]⟩,⟨2,0x3164dfe4108d9559e,0x110011000211,[.raw 2 0x35f5ff5 10 0x130020131012f012c06]⟩,⟨2,0x1d3d60921fc7fe59f8,0x110012001111,[.raw 2 0x35f7f55 14 0x1380130012c06013a0134012c06]⟩,⟨2,0xcc9578924a5124940,0x120101010011,[.raw 2 0x37dddf5 14 0x137022404013a0138012f022c08]⟩,⟨2,0x2a1a72896c6ec7ad4a,0x100100121100,[.raw 2 0x37df75f 25 0x12e0205391938053705350534052d01260a1d0a19020d2315]⟩,⟨2,0x39ef5b8e1ecb3be9aa,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0x3b174dd7c54c935ea,0x101101210011,[.raw 2 0x375ddf5 29 0x5320a2e0a2c0a22021f041d021b0419021606131915013a0138012c06]⟩,⟨2,0x179855df140789ce56,0x1010210000111,[.raw 2 0x1df7fd5 8 0x12f022404012c02]⟩,⟨2,0x186bbbee38801146f6,0x1010010201110,[.raw 2 0x1df7f57 11 0x12d02192c012b012a1907]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1369.length) := [(0x26a22829925537f2a4,3,38),(0x6cefbd156e6159bdf0,3,40),(0x15580ea03919237c50,13,13),(0x10c271b7b281341ca,13,43),(0x21b89fb6f994d97a6a,13,55),(0x307dbb7bc1771b9f022,13,56),(0x56466e95203c0a9e74,14,25),(0x2df439930d7bb36754,14,46),(0x19322f4c011e113423c,14,54),(0x5e2c931b54620b8994,14,56),(0x23f4ea67e032831e068,16,35),(0x3d2a842ef9602c118,16,45),(0x15c1b943b91af2eabce,16,46),(0x8202e27a8ad9ca6b6,16,49),(0x1b27e7264eaf8195cfc,16,51),(0x7eeff5ea2df9a46ea8,16,58),(0x19e134c3511a64d4c48,17,46),(0x1a0cbc66a19738106c0,17,56),(0x9e890b5a54590a9338,18,25),(0x1b84d8de97357ef4c70,18,35),(0xc298f6d635dc14eeb2,18,58),(0x28b0a743c6effb9290,19,25),(0x4ab2c4dc4a7745274c,20,44),(0xfdff8cd9e9e252d3b2,20,54),(0x2c925ab5a3119cad6e,23,58),(0x5da16f405a0ce284ec,24,25),(0x14f1227ba782e5cb7e2,24,44),(0xadf26191c477f984c,24,50),(0x4dfb725faa8f7f7d8,24,54),(0x202f81bfced4a1e5c,25,42),(0x219836acd5feb90dd6,25,47),(0x10fa8290961459f25ea,25,51),(0x1233add94af668e8d48,25,58),(0x58b66cb6090eebab6,26,56),(0x11d1e817e82e490e04,27,50),(0x4611cc38d6ca2c7e98,27,54),(0x1ceed4b0b9f416afd2a,27,57),(0x47635d01b3bfa34080,29,29),(0x185288ab9714193f454,29,36),(0xe9aea4c4f1ba742b2,29,43),(0x1b7ae1f80713082cbae,29,44),(0x1ab77cffab71931d0fc,30,36),(0xa20d91c527e75cf6a,30,46),(0xbdb86d582fa81d6fa,30,51),(0x2004116055437745696,30,52),(0x4afc06bb07f9d1bb5e,31,46),(0x41cba41898f623c677e,31,54),(0x8f5ea53b2a59f1ef94,31,57),(0xa2fc597dbe8a53f8c6,33,44),(0x474d329f79ba425406,33,46),(0x1c8a9f72802b4cc6290,34,34),(0x63be3952e6b70780248,35,53),(0x252cd3a4b1fc70477c8,36,36),(0x8c870dde00be5e28ec,36,43),(0x13d8bcbf7755fc6323,38,44),(0x30147182f2741b2700,38,46),(0x36839e7c29a52822800,39,39),(0x127f59c527cfa23158,40,44),(0x30c951a9583125147,40,58),(0x32ae753aba5dc4862f,41,44),(0xd1fda6948e1416161,42,54),(0x13888a6bcac011f33,43,43),(0x41e478a063a761ec76,43,53),(0x32039dae8607b66a8c,43,54),(0x26de4be95c059992cd6,44,52),(0x2a1b48b78fd80f1bff,45,49),(0x57fe423fc455d788490,45,53),(0x2869924c5888d0ba1f4,45,58),(0x98568811d428f1cfcc,49,49),(0x8a90d7b89274b8be7b,49,58),(0x441db7f4123bdf3a7ce,50,53),(0x1ec057fba6067c0dd3,51,51),(0x1bbb2b9c4137b893f2e,58,58)]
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
theorem conclusion : AffineWireTree.Solves t1369 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1369

namespace W113Vega13.C08.N1372
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1372
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1372.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,18763,0x100101111200,[.raw 2 0x37dd57f 8 0x12e020604012f02]⟩,⟨2,89813,0x1100100111200,[.raw 2 0x17df57f 12 0x131020b040132012f012c06]⟩,⟨2,12807,0x102101110000,[.raw 2 0x37dd5ff 8 0x13802012f020304]⟩,⟨2,68467,0x101102110000,[.raw 2 0x375f5ff 10 0x138020132020c020306]⟩,⟨2,74476,0x101102111000,[.raw 2 0x375f57f 8 0x12c020132020c04]⟩,⟨2,33687,0x101101210000,[.raw 2 0x375ddff 23 0x1380202932d082b032a281f28160a1528120a1002ac11]⟩,⟨2,0x1ac2c,0x1100100121100,[.raw 2 0x17df75f 12 0x131020b0401370135013206]⟩,⟨2,621,0x1000100121100,[.raw 2 0x1fdf75f 34 0x131027d3701af367d3501af3201af2c062b0128141d3c1b0a1a0a18018c0d03f419]⟩,⟨2,16928,0x1000100111200,[.raw 2 0x1fdf57f 25 0x131020537193619320f2f2d2c012b0c1b02180216160e5015]⟩,⟨2,17481,0x100100111200,[.raw 2 0x37df57f 8 0x12e02012f020604]⟩,⟨2,0x1af7d,0x10110201110,[.raw 2 0x3dd7f57 8 0x127020139022304]⟩,⟨2,0x1eb3e,0x1000110121100,[.raw 2 0x1fd775f 8 0x131020704013702]⟩,⟨2,92607,0x110011000211,[.raw 2 0x35f5ff5 10 0x130020131012f012c06]⟩,⟨2,46027,0x1101201010001,[.raw 2 0x177ddfd 6 0x13902012702]⟩,⟨2,64804,0x2101101010001,[.raw 2 0x375ddfd 6 0x13902012d02]⟩,⟨2,21330,0x111011000211,[.raw 2 0x3575ff5 25 0x537193619320f2f2d2c012b0c1b02180216160e5015013102]⟩,⟨2,10151,0x1111011000211,[.raw 2 0x1575ff5 22 0x22901260a210a1f0a1a0a160a11420e01a511013a02]⟩,⟨2,86206,0x1010010201110,[.raw 2 0x1df7f57 11 0x12d02192c012b012a1907]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1372.length) := [(992,0,0),(5523,0,1),(3310,0,2),(3716,0,3),(4570,0,4),(3725,0,5),(3010,0,6),(2923,0,7),(3632,0,8),(3998,0,9),(4783,0,10),(3701,0,11),(4409,0,12),(878,1,1),(5317,1,2),(3777,1,3),(2147,1,4),(3906,1,5),(4115,1,6),(5098,1,7),(3449,1,8),(3957,1,9),(2336,1,10),(3326,1,11),(3706,1,12),(24698,1,40),(1339,2,2),(3764,2,3),(5132,2,4),(3289,2,5),(3252,2,6),(3747,2,7),(3681,2,8),(2581,2,9),(5183,2,10),(3127,2,11),(3075,2,12),(0x4cd8c,2,58),(1890,3,3),(3738,3,4),(3792,3,5),(3730,3,6),(3730,3,7),(3797,3,8),(3766,3,9),(3707,3,10),(0x1fdfd7,3,11),(3768,3,12),(0x111122,3,15),(67324,3,22),(0x5d65b,3,33),(16737,3,38),(38816,3,40),(0x9ef72,3,45),(0x33b53,3,54),(0x18e771,3,55),(913,4,4),(3811,4,5),(4932,4,6),(3909,4,7),(4562,4,8),(4074,4,9),(2413,4,10),(4429,4,11),(3715,4,12),(1764,5,5),(4407,5,6),(3670,5,7),(4358,5,8),(3494,5,9),(4256,5,10),(3652,5,11),(2952,5,12),(1189,6,6),(3447,6,7),(2380,6,8),(5118,6,9),(3685,6,10),(3441,6,11),(5053,6,12),(1658,7,7),(3750,7,8),(3042,7,9),(4592,7,10),(3954,7,11),(3758,7,12),(1242,8,8),(4888,8,9),(3041,8,10),(3823,8,11),(5322,8,12),(0x17e7b3,8,58),(1557,9,9),(4283,9,10),(4461,9,11),(2360,9,12),(1243,10,10),(3680,10,11),(4234,10,12),(1718,11,11),(4230,11,12),(1175,12,12),(0x41c64,15,58),(0x81000,16,50),(0xd2f16,16,58),(0x6738a,18,50),(0x1ac3a,18,53),(0x28c94,18,57),(0x695c5,18,58),(47674,19,58),(0x3784d,20,50),(11053,20,58),(0x24f9c,22,53),(0x1d96a,24,58),(2305,25,43),(29927,25,53),(99519,27,58),(0x36183,29,36),(4087,29,40),(0x3e0bc,29,45),(0x2be60,30,58),(2249,31,40),(2395,34,40),(0xcddc4,34,50),(0xacada,34,58),(0x218cd1,35,53),(0xbdc20,35,57),(34632,36,38),(0xfaca1,36,50),(0x10fce6,36,54),(0x2b2430,36,55),(0xdf337,36,56),(182,40,43),(699,40,46),(11412,40,47),(9618,40,53),(16986,40,54),(9434,42,50),(2736,43,44),(5650,43,45),(3832,43,53),(7616,43,56),(0x2c314,45,45),(0x135cae,45,47),(0x5bcb9,45,50),(0x154aaf,45,53),(47330,45,55),(7624,49,53),(79304,50,52),(0x8dc3b,51,53),(0x5a6db,51,58),(92000,52,56),(0x69965,53,53),(89208,54,57),(0x4f8f5,56,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(11,![40,-30,26,-1,-16,15,-8,9,-27,-4,-40,19,11]),(58043,![1,-3,4,0,0,-1,2,1,-2,-2,-4,2,4]),(0x1aead,![3,-1,0,0,1,2,0,-1,-4,2,-2,-4,0]),(949,![40,-32,-17,0,-1,-16,32,20,28,-15,-6,-7,-38]),(542,![12,-37,35,0,-40,5,9,16,2,22,-27,-4,12]),(1101,![18,-8,5,0,13,-26,-26,14,20,-39,-16,29,40]),(63,![3,8,10,0,-31,-10,40,-15,36,-34,9,25,-32]),(1772,![10,-34,-40,0,26,-1,23,-22,26,32,-21,22,1])]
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
theorem conclusion : AffineWireTree.Solves t1372 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1372

namespace W113Vega13.C08.N1374
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1374
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1374.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 26 → CachedRows.Data := ![⟨2,0x501cccea3d731fc87f1e,0x1100100110200,[.raw 2 0x17df5ff 14 0x133020b040132012f012c020308]⟩,⟨2,0x4da6639dd95eeaeceec,0x1100100111200,[.raw 2 0x17df57f 12 0x12e020c040132012f012c06]⟩,⟨2,0x7fcb8bd4647a06e2bdec,0x1101210000,[.raw 2 0x3f5ddff 23 0x13b020a3605300a2d012b021e041608120810060e1e13]⟩,⟨2,0x4440bb9dc37b71b6fe8e,0x1101211000,[.raw 2 0x3f5dd7f 30 0x13b0203041936132b092a03a9230a150513051201b910050f5f0e03db15]⟩,⟨2,0x2b0cc9dc35248bbdcaf0,0x1102110000,[.raw 2 0x3f5f5ff 10 0x13b020130020c020306]⟩,⟨2,0x532f44cfced04a9c3814,0x1102111000,[.raw 2 0x3f5f57f 10 0x13b0203040130020c04]⟩,⟨2,0x71e04e7650d310bef50,0x1000100110200,[.raw 2 0x1fdf5ff 28 0x133020537193619320f2f2d2c012b0c1b02180216160e01a0035017]⟩,⟨2,0x2fdbf9901f02c7fd10be,0x100100111200,[.raw 2 0x37df57f 31 0x12e02323b01fa340293321931322f192d012809265a1601820e640304bf17]⟩,⟨2,0x218c1f3deea1f6bbaf4e,0x1100100121100,[.raw 2 0x17df75f 12 0x12e020c0401370135013206]⟩,⟨2,0x86387bcc5369bd19f2ea,0x1000100121100,[.raw 2 0x1fdf75f 35 0x13102193b01c83701af367d357d327d2c062b0128141f3c1b0a19141801820d03f41b]⟩,⟨2,0x1c0a8407caf44bacd02,0x1110012000111,[.raw 2 0x15f7fd5 10 0x130020c04013b020304]⟩,⟨2,0xb8eab68f1d0449a068c,0x1110210000111,[.raw 2 0x15f7fd5 12 0x12f0224020b06013b020304]⟩,⟨2,0x3c55ce11841a833427f2,0x1110010201111,[.raw 2 0x15f7f55 23 0xa3605300a2d012b021e041608120810060e1e13013b02]⟩,⟨2,0x29c2b020447e31abb674,0x1110210001111,[.raw 2 0x15f7f55 27 0x4639502f032b0221201f021804123e10020d018c03019b15013b02]⟩,⟨2,0x6249881845b16c1597b2,0x110011000211,[.raw 2 0x35f5ff5 10 0x130020131012f012c06]⟩,⟨2,0x18a3886d14a203c9ebc,0x110012000111,[.raw 2 0x35f7fd5 10 0x13002013b020c020306]⟩,⟨2,0x5a352b17ee8032c05fa8,0x1000110121100,[.raw 2 0x1fd775f 8 0x131020704013702]⟩,⟨2,0x23767b620b139110cdbe,0x1101001210001,[.raw 2 0x177ddfd 8 0x139022304012702]⟩,⟨2,0x12ee11309bf3a198f2a6,0x1101100111002,[.raw 2 0x175f57f 10 0x1390222020306013202]⟩,⟨2,0x586efedc2cca85ff4fa,0x1001120111000,[.raw 2 0x1f5f57f 6 0x13502013002]⟩,⟨2,0x78ffaac468404a4f5a4e,0x10110201110,[.raw 2 0x3dd7f57 8 0x127020139022304]⟩,⟨2,0xd54ee97e3a75c94e204,0x1110010021111,[.raw 2 0x15f7f55 29 0x531052f0f2e0a2d012b0221021f02180610060e0a0d28031e19013b02]⟩,⟨2,0x1c0e7e69fce9974560ba,0x1101101010002,[.raw 2 0x175ddff 10 0x1390201320222020306]⟩,⟨2,0x6aa18df523008bd64686,0x2101101010001,[.raw 2 0x375ddfd 6 0x13902012d02]⟩,⟨2,0x1e5d02b71b0a2810c64c,0x111011020011,[.raw 2 0x3575ff5 35 0x193b01c83701af367d357d327d2c062b0128141f3c1b0a19141801820d03f41b013102]⟩,⟨2,0x19478763ddfc1e5ceb82,0x111001020011,[.raw 2 0x357dff5 8 0x137020131020704]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1374.length) := [(0x8b3264b49e90f57b1744,3,38),(0x5204ca4eff73278ac866,3,40),(0x36b10e970f2a7cfca8da,3,41),(0x21baf1677b6f25c1cec,3,43),(0x5486f67465779f5cd76,13,43),(0x85d6e3c1097e90b94802,13,52),(0xd33d74d7adbcc7a3811e,13,58),(0x1f16f2ad93ba60631f80,16,16),(0x3f8d3eee8b81bbcaf6ec,16,43),(0x19b18662aa6b2e4fd60,16,46),(0x25aa55857f2ba334a4f4c,16,54),(0x187aad4f7833ed1fd5ae6,17,46),(0x1639eafc41de42338a94,18,43),(0x54a86d5e12baa03fd06e,18,46),(0x909fbe00cb7c21a6b32,19,55),(0x28d1628e622d2a89bba0c,20,45),(0xb758ad00af3851c971a,20,50),(0x2f664d5dbd85e295beb76,20,54),(0x214f669e26d5cd61fed8,21,47),(0x916bfcf7b8365ee7712,22,43),(0x8d4827e0051096b8ad88,22,47),(0x4fdf4e2ecbedc23a45b2,22,58),(0x6df9a9fa9774d284cab6,23,59),(0x18c09f8deee9e9d01fa4c,24,45),(0xbf050eca802b2ed9e46,24,49),(0x1a4a59110115b506b6e04,24,51),(0x5771d2a8d08bef26bf2,25,43),(0xa908e0ba73afe2d2c2bc,25,47),(0x9a1dcbb1ef43be41d35a,25,53),(0x2c55c15f77e5d83eb434,26,35),(0x1e4974ef2b75a7f6497e,27,50),(0x1098a56d734c3323c81a,27,59),(0x77a84f22004e04c93658,29,29),(0x14268590dec3ec7db010,29,30),(0x7516aae08a1ae56d1eb4,29,32),(0x4a09e874cdac2f6e62890,29,36),(0x83f4f52881f3064f29e,29,43),(0xf939051613f18717fa9a,29,45),(0x1fa72daadee3bf7f9671c,29,54),(0x229bb4d2a6f37fd8f16c,31,31),(0x377470f5017ab7ad16948,31,36),(0xb513d7339fb108067b0,31,40),(0x34838b87c11b3743147e,31,46),(0x1413b9b86e6bc0d753ad2,31,51),(0x59e64e051e199418854e,32,46),(0xa88bc04d4adc72373026,32,53),(0x5c182e5cdbc1b3329272,35,52),(0x23afc160bae65440895a,36,38),(0x177b46a779cf4f591bc,40,43),(0x19e4b7dff4fa8be45401,40,47),(0x7e1e1cc7f51dc290b95,40,53),(0x1706d57b4dbe0e9d2d7f,40,54),(0x3aacf1739f1b0bc27fba,40,59),(0x6504a8b83ad00155493,41,54),(0x2c298f5b7f06cfbeddc,43,43),(0xd14ae13c495913158d4,43,45),(0x2e0e885cee9e9a390532,43,53),(0x613a04df6a3e6bbbacfe,43,54),(0x2217a57df19d3a476ab9,43,58),(0x17325b057a2bb7bec68b6,45,53),(0x247a38eea3bdb8c53ed96,51,51),(0x146370bf28f001a24f7bd,51,52),(0x1dc12c5ce6b6072c06a5d,52,55),(0x4c8e95d634764a35fe7f1,59,59)]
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
theorem conclusion : AffineWireTree.Solves t1374 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1374

namespace W113Vega13.C08.N1376
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1376
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1376.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,61463,0x1012010000111,[.raw 2 0x1df7fd5 6 0x12f02012c02]⟩,⟨2,2088,0x1012010001111,[.raw 2 0x1df7f55 8 0x12f020304013802]⟩,⟨2,0x261d6,0x1210010001111,[.raw 2 0x1df7f55 6 0x13b02013802]⟩,⟨2,6533,0x102101111000,[.raw 2 0x37dd57f 6 0x12c02012f02]⟩,⟨2,34319,0x101101210000,[.raw 2 0x375ddff 23 0x1380202932d082b032a281f28160a1528120a1002ac11]⟩,⟨2,39308,0x1110010001211,[.raw 2 0x15f7f75 12 0x13b02013801320131020908]⟩,⟨2,70049,0x1100100111200,[.raw 2 0x17df57f 10 0x12e020c040132020904]⟩,⟨2,0x2a1e1,0x1000100111200,[.raw 2 0x1fdf57f 25 0x131020537193619321e2c012b0c1b02180216160e1e095015]⟩,⟨2,23838,0x1000110121100,[.raw 2 0x1fd775f 8 0x131020704013702]⟩,⟨2,57443,0x2000100111100,[.raw 2 0x3fdf55f 6 0x13102013a02]⟩,⟨2,47311,0x110120001110,[.raw 2 0x35dff57 12 0x13c02013901350132022308]⟩,⟨2,25031,0x10210101110,[.raw 2 0x3df7757 6 0x12702013902]⟩,⟨2,83773,0x1010010201110,[.raw 2 0x1df7f57 11 0x12d02192c012b012a1907]⟩,⟨2,0x1babb,0x210110001110,[.raw 2 0x3dd7f57 8 0x13c020139022304]⟩,⟨2,90515,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,7735,0x2101101010001,[.raw 2 0x375ddfd 6 0x13902012d02]⟩,⟨2,8621,0x111001020011,[.raw 2 0x357dff5 8 0x137020131020704]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1376.length) := [(357,0,0),(991,0,1),(1018,0,2),(837,0,3),(806,0,4),(816,0,5),(819,0,6),(768,0,7),(805,0,8),(786,0,9),(772,0,10),(815,0,11),(811,0,12),(228,1,1),(725,1,2),(846,1,3),(941,1,4),(901,1,5),(654,1,6),(811,1,7),(934,1,8),(949,1,9),(1143,1,10),(580,1,11),(628,1,12),(358,2,2),(793,2,3),(918,2,4),(816,2,5),(749,2,6),(806,2,7),(861,2,8),(870,2,9),(1013,2,10),(681,2,11),(727,2,12),(431,3,3),(723,3,4),(831,3,5),(870,3,6),(853,3,7),(852,3,8),(867,3,9),(920,3,10),(848,3,11),(836,3,12),(0x417f4,3,37),(0x440c5,3,38),(0x209bc,3,40),(0xa653b,3,53),(0x235f1a,3,56),(0x63453,3,58),(374,4,4),(796,4,5),(785,4,6),(768,4,7),(857,4,8),(890,4,9),(922,4,10),(663,4,11),(779,4,12),(404,5,5),(919,5,6),(844,5,7),(815,5,8),(792,5,9),(732,5,10),(979,5,11),(897,5,12),(364,6,6),(867,6,7),(916,6,8),(921,6,9),(1061,6,10),(668,6,11),(784,6,12),(400,7,7),(921,7,8),(890,7,9),(952,7,10),(883,7,11),(759,7,12),(342,8,8),(773,8,9),(602,8,10),(990,8,11),(1052,8,12),(347,9,9),(566,9,10),(1123,9,11),(969,9,12),(122,10,10),(1276,10,11),(1137,10,12),(37511,10,25),(0x61de9,10,60),(261,11,11),(758,11,12),(343,12,12),(0x244f2,13,45),(0x2fde1,13,51),(7834,13,52),(27250,17,51),(0x70db7,20,50),(44982,20,53),(0xa4eb9,20,56),(63216,22,60),(0xba617,24,45),(0x21692,24,50),(38814,25,29),(33964,25,32),(0x33444,25,45),(0x3b5c2,25,51),(65154,25,55),(0x19e32,28,60),(98414,29,35),(16796,29,43),(0x1ac43,29,54),(0x8c19c,29,56),(18667,30,50),(85946,31,50),(46581,32,50),(0x68b51,32,60),(8632,34,40),(0x9b3f4,34,60),(35905,35,40),(9031,36,38),(63728,36,43),(0xa79b4,36,50),(0x7f2a7,36,55),(0x110b1f,37,50),(1585,38,49),(28998,38,52),(28759,39,50),(1301,40,43),(9523,40,44),(67585,40,46),(23789,40,50),(19284,40,53),(14249,40,54),(91607,43,45),(35351,43,52),(474,43,60),(0x33f62,44,50),(0x16b1c7,44,51),(0x1abb99,45,45),(0x1821ab,45,47),(0xe5907,45,52),(0x61309,45,55),(0x11fb80,45,60),(0x3c6bc,46,50),(0x8afc2,46,51),(1959,49,50),(0x10fd4e,49,51),(0x23f41,49,54),(0x9c69d,49,56),(0x2fba1,50,60),(0x1b721,51,54),(0xe7b18,51,60),(0x737f0,52,59),(0x1db67,58,59),(0x11651a,60,60)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(992,![3,-23,-11,-2,-8,7,-14,-5,18,19,40,-27,-18]),(30365,![1,1,-4,1,4,1,-1,1,-1,-3,1,0,-2]),(90925,![3,-1,-1,2,1,-4,-3,4,1,1,-1,-3,3])]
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
theorem conclusion : AffineWireTree.Solves t1376 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1376

namespace W113Vega13.C08.N1378
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1378
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1378.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0x19a42,0x1210010001111,[.raw 2 0x1df7f55 6 0x13b02013802]⟩,⟨2,45876,0x1110010001211,[.raw 2 0x15f7f75 12 0x13b0201330132012f022c08]⟩,⟨2,71168,0x1012010000111,[.raw 2 0x1df7fd5 6 0x12f02012c02]⟩,⟨2,32246,0x101101210000,[.raw 2 0x375ddff 23 0x1380202932d082b032a281f28160a1528120a1002ac11]⟩,⟨2,4958,0x101101211000,[.raw 2 0x375dd7f 11 0x12c02192d012b012a1907]⟩,⟨2,38439,0x1000100110200,[.raw 2 0x1fdf5ff 28 0x133020537193619320f2f2d2c012b0c1b02180216160e01a0035017]⟩,⟨2,0x24c16,0x1000100111200,[.raw 2 0x1fdf57f 25 0x131020537193619320f2f2d2c012b0c1b02180216160e5015]⟩,⟨2,88697,0x1000110121100,[.raw 2 0x1fd775f 34 0x4b3d7d3b193901fa3501af3201c83101962e022b07263224141f281903a919013702]⟩,⟨2,12952,0x100100111200,[.raw 2 0x37df57f 23 0x12e02053c19341e32052f0126081602140c0e0a033c13]⟩,⟨2,4016,0x111011000211,[.raw 2 0x3575ff5 25 0x537193619320f2f2d2c012b0c1b02180216160e5015013102]⟩,⟨2,66776,0x1000110101120,[.raw 2 0x1fd775f 8 0x13d020304013702]⟩,⟨2,7282,0x100100121100,[.raw 2 0x37df75f 39 0x12e024b3c01c83701c83502933402de32192f01c82d062b04280726321401a00d01960305bc1b]⟩,⟨2,89372,0x110110201110,[.raw 2 0x35d7f57 30 0x37360535052e2d2c022b3227041e021d021c161b021a2c1001aa19013c02]⟩,⟨2,36510,0x2000100111100,[.raw 2 0x3fdf55f 6 0x13102013a02]⟩,⟨2,60549,0x1101001210001,[.raw 2 0x177ddfd 10 0x13c013a012e06012702]⟩,⟨2,8558,0x110110200110,[.raw 2 0x35d7fd7 14 0x1380136012f022408013c020304]⟩,⟨2,24181,0x1001001210001,[.raw 2 0x1f7ddfd 30 0x13c0237360535052e2d2c022b3227041e021d021c161b021a2c1001aa19]⟩,⟨2,83309,0x2101101010001,[.raw 2 0x375ddfd 6 0x13902012d02]⟩,⟨2,37493,0x1101201010001,[.raw 2 0x177ddfd 6 0x13902012702]⟩,⟨2,32042,0x111011020011,[.raw 2 0x3575ff5 37 0x1af3701af367d3501963201962c062b01280a1f0a1d3c1b0a19141801820d03f41b013102]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1378.length) := [(7286,0,0),(14508,0,1),(13783,0,2),(13785,0,3),(13920,0,4),(13239,0,5),(13782,0,6),(14265,0,7),(13395,0,8),(13920,0,9),(13844,0,10),(13217,0,11),(14046,0,12),(6635,1,1),(14211,1,2),(13829,1,3),(13958,1,4),(13515,1,5),(14136,1,6),(13757,1,7),(13673,1,8),(13990,1,9),(13588,1,10),(13967,1,11),(14020,1,12),(6503,2,2),(13829,2,3),(15115,2,4),(14040,2,5),(13155,2,6),(13456,2,7),(14174,2,8),(13167,2,9),(14399,2,10),(13948,2,11),(13407,2,12),(7003,3,3),(13689,3,4),(13941,3,5),(13971,3,6),(13962,3,7),(13975,3,8),(13935,3,9),(13931,3,10),(13930,3,11),(13929,3,12),(0x342d3,3,13),(0xccbce,3,37),(0x2582a,3,38),(70314,3,40),(12591,3,41),(0x2665d,3,45),(0x1c3ae9,3,53),(93412,3,60),(6524,4,4),(13521,4,5),(14224,4,6),(13817,4,7),(13617,4,8),(14122,4,9),(13296,4,10),(13727,4,11),(14050,4,12),(7249,5,5),(14077,5,6),(13810,5,7),(14030,5,8),(14111,5,9),(13637,5,10),(14276,5,11),(13897,5,12),(6850,6,6),(14069,6,7),(14019,6,8),(13600,6,9),(14218,6,10),(13739,6,11),(13718,6,12),(7209,7,7),(13674,7,8),(14115,7,9),(13959,7,10),(13562,7,11),(13967,7,12),(7164,8,8),(13789,8,9),(13997,8,10),(14064,8,11),(13647,8,12),(7022,9,9),(14086,9,10),(13753,9,11),(13916,9,12),(6982,10,10),(14031,10,11),(14030,10,12),(7247,11,11),(14043,11,12),(7111,12,12),(0x1fc40,12,43),(0x63b36,12,50),(4452,13,43),(23076,13,45),(44988,13,60),(28480,14,45),(0x58956,20,50),(55203,20,56),(15254,20,61),(0x9a001,24,45),(0x42368,24,49),(58614,24,61),(0x28176,25,60),(0x42b7c,29,36),(0x4abef,29,54),(0x4c384,29,56),(95620,29,61),(75,31,40),(0x1be74,36,43),(0xa93de,36,46),(0x6e2c6,36,47),(0x251e43,36,54),(0x64cfc,36,56),(7890,38,50),(22532,38,61),(0xb9216,39,56),(436,40,43),(29654,40,46),(29832,40,50),(2400,40,54),(33964,43,45),(4139,43,51),(4639,43,53),(0xb3cb7,44,49),(0x8c9e6,44,51),(0x499cc,44,56),(0xf0ee8,45,47),(0x39519,45,50),(0x15075c,45,54),(0x54156,45,59),(0x8d81d,45,61),(0x1d2ea,47,50),(0x2b9b4,47,53),(0x2c7b1,47,61),(0x58329,49,53),(5325,49,56),(0x6bdfc,49,61),(0x1a202,50,50),(38308,50,52),(0x899a7,50,53),(0x3bacb,50,58),(0x692b3,50,60),(0x1f01e,53,53),(0x92eca,53,60),(0x21880,54,58),(0x859ad,57,60)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(24073,![1,-4,-1,0,-2,1,-1,1,3,2,3,-3,-3]),(459,![6,-28,40,0,-34,-4,29,3,-5,17,-26,4,11]),(1216,![27,-9,-36,0,3,12,-10,24,-35,40,-10,-7,28]),(1043,![15,1,7,0,-8,2,16,-4,-26,-12,-30,29,40]),(320,![1,32,-2,0,20,-31,-40,-32,0,-14,39,27,24]),(50011,![1,1,1,0,-3,-2,3,-1,4,-2,0,3,-2]),(158,![40,8,-11,0,4,-29,4,20,-11,-2,4,-27,3])]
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
theorem conclusion : AffineWireTree.Solves t1378 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1378

namespace W113Vega13.C08.N1379
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1379
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1379.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,7339,0x101102111000,[.raw 2 0x375f57f 10 0x12c02013a0132013106]⟩,⟨2,75823,0x101101210000,[.raw 2 0x375ddff 23 0x1380202932d082b032a281f28160a1528120a1002ac11]⟩,⟨2,0x43f2a,0x1000100111200,[.raw 2 0x1fdf57f 19 0x13102053d053805360532041b021a040e140f]⟩,⟨2,73651,0x1210010001111,[.raw 2 0x1df7f55 6 0x13b02013802]⟩,⟨2,0x1f75f,0x110110201110,[.raw 2 0x35d7f57 30 0x37360535052e2d2c022b3227041e021d021c161b021a2c1001aa19013c02]⟩,⟨2,7596,0x111011000211,[.raw 2 0x3575ff5 19 0x53d053805360532041b021a040e140f013102]⟩,⟨2,34874,0x120101011001,[.raw 2 0x37ddd7d 12 0x13d0224040138012f012d06]⟩,⟨2,65907,0x1020110100110,[.raw 2 0x1fd77d7 10 0x13a0133012706013d02]⟩,⟨2,39849,0x1000110121100,[.raw 2 0x1fd775f 8 0x131020704013702]⟩,⟨2,23912,0x2111011000011,[.raw 2 0x3575ff5 6 0x13a02013102]⟩,⟨2,48203,0x121101010001,[.raw 2 0x375ddfd 12 0x13d0138012f022408012d02]⟩,⟨2,57792,0x1101201010001,[.raw 2 0x177ddfd 6 0x13902012702]⟩,⟨2,12032,0x111011020011,[.raw 2 0x3575ff5 29 0xf3d23360a351432142c012b021e0a1d0a1b06190618180d5519013102]⟩,⟨2,21118,0x1121001010001,[.raw 2 0x177ddfd 10 0x13d013a013306012702]⟩,⟨2,13865,0x1012010000111,[.raw 2 0x1df7fd5 6 0x12f02012c02]⟩,⟨2,50585,0x1001001210001,[.raw 2 0x1f7ddfd 30 0x13c0237360535052e2d2c022b3227041e021d021c161b021a2c1001aa19]⟩,⟨2,52439,0x1101001210001,[.raw 2 0x177ddfd 10 0x13c0139013606012702]⟩,⟨2,7836,0x1021010100110,[.raw 2 0x1f777d7 12 0x138012f012d06013d022404]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1379.length) := [(5473,0,0),(11166,0,1),(11047,0,2),(11168,0,3),(11062,0,4),(11083,0,5),(10991,0,6),(11146,0,7),(11186,0,8),(10991,0,9),(11189,0,10),(11062,0,11),(11041,0,12),(5881,1,1),(10873,1,2),(11064,1,3),(11542,1,4),(10887,1,5),(11115,1,6),(10974,1,7),(10900,1,8),(10261,1,9),(10771,1,10),(11852,1,11),(11671,1,12),(0x47bbf,1,61),(5552,2,2),(11028,2,3),(10961,2,4),(11040,2,5),(11014,2,6),(11139,2,7),(11213,2,8),(11390,2,9),(11406,2,10),(10605,2,11),(10680,2,12),(5526,3,3),(11101,3,4),(11088,3,5),(11113,3,6),(11041,3,7),(11077,3,8),(11122,3,9),(11057,3,10),(11068,3,11),(11114,3,12),(0xe7990,3,13),(0x158b79,3,24),(38421,3,38),(30958,3,43),(0x13c5c8,3,50),(0x1820b6,3,51),(0x1a0b74,3,53),(0x14e496,3,54),(0x168e9b,3,56),(0xa8ce4,3,58),(0x1b871f,3,61),(5638,4,4),(11033,4,5),(11103,4,6),(11074,4,7),(10918,4,8),(10543,4,9),(10783,4,10),(11692,4,11),(11619,4,12),(5528,5,5),(11070,5,6),(11089,5,7),(11175,5,8),(11306,5,9),(11228,5,10),(10821,5,11),(10850,5,12),(5518,6,6),(11109,6,7),(11161,6,8),(11004,6,9),(11116,6,10),(11075,6,11),(11108,6,12),(5497,7,7),(11058,7,8),(11191,7,9),(11045,7,10),(11000,7,11),(10975,7,12),(5488,8,8),(11307,8,9),(10949,8,10),(11048,8,11),(11121,8,12),(5993,9,9),(11488,9,10),(10159,9,11),(10276,9,12),(5521,10,10),(10845,10,11),(10914,10,12),(5975,11,11),(11787,11,12),(5771,12,12),(46606,12,43),(22764,16,54),(0x19a70,18,61),(31798,20,36),(0x640ca,20,50),(0x2afb8,20,56),(0x22704,24,36),(0x405be,24,60),(0x5b2bc,25,51),(0x19219,25,60),(0x7e354,29,36),(0x51593,29,46),(51161,29,54),(21161,29,56),(70573,29,61),(0x37e0f,31,61),(0x2428d,34,45),(0x29a03,34,51),(0x635b3,34,53),(57969,34,61),(37324,35,53),(0x38b461,36,46),(0x999b9,36,47),(0x21cf5c,36,50),(0xd2081,36,51),(0x245aef,36,54),(0x172a71,36,61),(0xb9bf0,39,56),(5127,40,50),(36924,43,53),(11272,43,57),(31828,43,58),(16936,43,60),(7354,43,61),(0x6c542,44,50),(0xb8d8e,44,56),(77389,44,61),(0xd9bcc,45,46),(0xd7113,45,47),(0xd3234,45,53),(0x7d4d4,45,54),(0xb26c1,45,59),(0x162688,46,51),(98680,46,56),(0x1496a7,46,61),(0x3a1c6,49,51),(0x15a5c4,49,53),(0x2bc84,50,50),(0x67f17,50,53),(0x12ca74,50,60),(0x47c32,51,52),(0x4b892,51,59),(0x75d77,52,61),(0x8b58e,53,60),(0xea4b4,57,60),(0x25bbc,60,60),(0x35cb2,60,61)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(828,![1,33,-15,0,24,-10,1,-4,-5,-40,-14,38,31]),(819,![20,-12,36,0,-26,16,19,-11,-34,14,-40,23,19]),(27403,![4,-2,-4,0,1,2,-1,3,-3,-1,-1,-1,0]),(19180,![1,-2,1,0,0,-1,3,1,2,-4,-1,-1,-2])]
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
theorem conclusion : AffineWireTree.Solves t1379 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1379

namespace W113Vega13.C08.N1381
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1381
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1381.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 27 → CachedRows.Data := ![⟨2,0xdf8bc0c95960f07fd28,0x1102111000,[.raw 2 0x3f5f57f 10 0x13a0203040130020c04]⟩,⟨2,0x3e9536b93d2a8d4adae,0x1001102110000,[.raw 2 0x1f5f5ff 10 0x13a020c040130020304]⟩,⟨2,0x61a44bd5e7eccf13fad,0x1100100110200,[.raw 2 0x17df5ff 14 0x133020b040132012f012c020308]⟩,⟨2,0x10adc03536f9b6fa6168,0x1102110000,[.raw 2 0x3f5f5ff 10 0x13a020130020c020306]⟩,⟨2,0x2666e06990583e6d463,0x1101210000,[.raw 2 0x3f5ddff 23 0x13a020a3605300a2d012b021e041608120810060e1e13]⟩,⟨2,0x30f16dfdbf0a41cff74,0x1201110000,[.raw 2 0x3f7d5ff 12 0x13a02012f0224020b020308]⟩,⟨2,0xe58f4486c0785394a1c,0x1000100121100,[.raw 2 0x1fdf75f 30 0x1310204f13904f12c1a2b0126141e0a1d0a1c02841b141a04920d0aad15]⟩,⟨2,0x50342284a47ee201a0f,0x1000100110200,[.raw 2 0x1fdf5ff 25 0x1330219390537142f322c012b0c1f02180216160e32033715]⟩,⟨2,0x414b207283855a23226,0x101100110200,[.raw 2 0x375f5ff 14 0x138012f012e060132020c020306]⟩,⟨2,0x274f3fe1c1d1ad4a05a,0x1100100121100,[.raw 2 0x17df75f 12 0x131020b0401370135013206]⟩,⟨2,0x54947c1abc94803426e,0x100100111200,[.raw 2 0x37df57f 31 0x12e02323a01fa340293321931322f192d012809265a1601820e640304bf17]⟩,⟨2,0x4ffb5c17c9602f2641d,0x101101210000,[.raw 2 0x375ddff 23 0x1380202932d082b032a281f28160a1528120a1002ac11]⟩,⟨2,0x1413f9a9fb57626dc24,0x101101211000,[.raw 2 0x375dd7f 11 0x12c02192d012b012a1907]⟩,⟨2,0xa9bbcaf4b9360bf0a62,0x1001120111000,[.raw 2 0x1f5f57f 6 0x13502013002]⟩,⟨2,0xcf767a1b89e46c8262a,0x1110010201111,[.raw 2 0x15f7f55 23 0xa3605300a2d012b021e041608120810060e1e13013a02]⟩,⟨2,0x67f4e409ab9afdbd22,0x110011000211,[.raw 2 0x35f5ff5 10 0x130020131012f012c06]⟩,⟨2,0x8c3e6b6592fd2eeeb24,0x1000110121100,[.raw 2 0x1fd775f 8 0x131020704013702]⟩,⟨2,0x795bad770bc354298c5,0x11011020011,[.raw 2 0x3d75ff5 12 0x13701350132060131020b04]⟩,⟨2,0x3b564387d2c65571507,0x111011020011,[.raw 2 0x3575ff5 30 0x4f13904f12c1a2b0126141e0a1d0a1c02841b141a04920d0aad15013102]⟩,⟨2,0x16730c722adc55df61,0x1010010200111,[.raw 2 0x1df7fd5 11 0x192d012b012a1907012c02]⟩,⟨2,0x3fd59b7e736ca2b71bd,0x1110010200111,[.raw 2 0x15f7fd5 30 0x1936132b092a03a9230a150513051201b910050f5f0e03db15013a020304]⟩,⟨2,0x30dc4251729ff9be9e0,0x1110210001111,[.raw 2 0x15f7f55 12 0x12f0224020b020308013a02]⟩,⟨2,0xe7c186b770d2d543656,0x10010201110,[.raw 2 0x3df7f57 21 0x1390205380533022b022a022918121211020e6e11]⟩,⟨2,0xbd20f3eeb56fe27a08a,0x1101101010021,[.raw 2 0x175ddfd 8 0x134020b04013902]⟩,⟨2,0xdda2487dd9135e53c,0x1010210001111,[.raw 2 0x1df7f55 10 0x12f0224020306013802]⟩,⟨2,0xd069cca74cba99ff01,0x10010101120,[.raw 2 0x3df775f 8 0x139020134020b04]⟩,⟨2,0x6963d24fd3b1ef8a2f,0x110010101120,[.raw 2 0x35f775f 6 0x13602013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1381.length) := [(0x1111fe3a046096981d62,3,38),(0x2243a0b5b274a430b24,3,43),(0x165f5c084e68758e5750,13,29),(0x2540b8f0fe1f552058f0,13,52),(0x2922fe830688887b2e94,14,47),(0x6b8dc9fa8f3033e5cd0,16,16),(0x2be03da35b379d120bc,16,25),(0x59abca5256bbc048194,16,43),(0x255738cac12b73077c6,16,46),(0x1cefc5debcb23dd8736,16,54),(0x92b31aa73ab7c2cc922,17,46),(0x33837d800d0bd8ac9b8,18,24),(0x745d8ca30ec625a66c0,18,26),(0x32e6001d91f5efdfde8,18,43),(0x7193e2df6a205a5df78,18,47),(0x358f5f88923ead608d14,18,58),(0x1b62d82fa6780762ad8,19,19),(0x22142c45d360f2be7980,19,46),(0x2a8f3f9d627ab24bf769,20,54),(0x65a098cf8cd16db0db6b,20,57),(0x3d54e2d69ea8601f4bc,23,53),(0xb06d095ba97ee29f51e,24,49),(0x3d0a7e2f642386c2ea4a,24,51),(0xadba198915ad4fb1e0,25,29),(0x3b6b33c9a86ab5d6814,25,34),(0x4ca2ae97a5f8294627b8,25,47),(0x26d46eccc2eac3f37d0,25,52),(0x42a4e65ecc24e3fa0f40,25,53),(0x1b2f9f2931fa8ce0c1c8,27,36),(0xc216a940b042a1a3b22,27,57),(0x50af7f4c0de5aaca58,28,57),(0x7593e40cff2c64a8557c,29,36),(0x5128012caeae9245de,29,40),(0x2d0bc9b7f7a968b8cb6,29,43),(0x4733136d41c43a2a2cdc,29,54),(0xe18b02637842e79bbf2,30,46),(0x2ae26c3bea9cd63b2faa,30,53),(0xb48c21210af546ca1754,31,36),(0x55cef2d4fa3a62f2ba,31,40),(0x113a0869e63ad09530,31,41),(0x1525a6c2e9de0adeaaa,31,56),(0xa541d5f480c7c0cb182,31,58),(0x18f461bca16a1a0a2f98,32,53),(0x71f6fb7237c95e205fe,34,43),(0x2effd5d7c171b2edcee,38,46),(0x608295419a4f4527b8,38,53),(0x2a3153ea8fdc2d8fd2,40,43),(0x22cc6e1e0c27709561d,40,47),(0xabac120638248a437e,40,52),(0x4a8540f3152b8d95007,40,53),(0x377e5449cf30d77bee6,40,57),(0x30765cdb88f5e35848,41,52),(0x2f631ba7df98fcc5218,41,57),(0x11af122340997d59ce8,42,46),(0x35c85ed0625b6edf8d7,42,57),(0x21637c43b80a200e449,42,58),(0x1aecfbf5aaf03c74e2,43,43),(0x53b5fff9eaf0c538fa0,43,53),(0x63abe0360a980afde4e,43,57),(0x1d916d306645c27b0b87,45,52),(0x2450ac6005cee1a2be12,46,51),(0x2bd6adc198c5b78c8bab,49,49),(0x11e6c0ea3f32b87a4afe,51,51),(0x574c0177451b0eb88131,51,52),(0xcd4c1c51fd682db34b3b,58,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 4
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
theorem conclusion : AffineWireTree.Solves t1381 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1381

namespace W113Vega13.C08.N1382
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1382
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1382.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,41738,0x1100100111200,[.raw 2 0x17df57f 12 0x131020b040132012f012c06]⟩,⟨2,51375,0x1000100111200,[.raw 2 0x1fdf57f 32 0x1310202f73919373236323203a92c102b01260a1c01be1b141a02de0e07b617]⟩,⟨2,24829,0x1101102110000,[.raw 2 0x175f5ff 10 0x138020c040132020304]⟩,⟨2,77822,0x1101102111000,[.raw 2 0x175f57f 8 0x12c020c04013202]⟩,⟨2,57365,0x201101110000,[.raw 2 0x3f5d5ff 6 0x13802013a02]⟩,⟨2,0x1c0cd,0x101101210000,[.raw 2 0x375ddff 23 0x1380202932d082b032a281f28160a1528120a1002ac11]⟩,⟨2,0x2df18,0x1000110121100,[.raw 2 0x1fd775f 8 0x131020704013702]⟩,⟨2,57972,0x1210010001111,[.raw 2 0x1df7f55 6 0x13a02013802]⟩,⟨2,0x19303,0x1110010001211,[.raw 2 0x15f7f75 12 0x13a0201330132012f022c08]⟩,⟨2,0x18b5c,0x110011000211,[.raw 2 0x35f5ff5 10 0x130020131012f012c06]⟩,⟨2,13125,0x1101101010021,[.raw 2 0x175ddfd 8 0x134020b04013902]⟩,⟨2,0x1dfbf,0x1010010201110,[.raw 2 0x1df7f57 11 0x12d02192c012b012a1907]⟩,⟨2,45499,0x111011020011,[.raw 2 0x3575ff5 30 0x4f13904f12c1a2b0126141e0a1d0a1c02841b141a04920d0aad15013102]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1382.length) := [(5655,0,0),(11143,0,1),(10736,0,2),(11363,0,3),(10639,0,4),(10072,0,5),(11215,0,6),(11565,0,7),(10559,0,8),(11396,0,9),(11313,0,10),(10821,0,11),(10888,0,12),(5127,1,1),(11378,1,2),(11101,1,3),(10402,1,4),(10493,1,5),(11452,1,6),(11568,1,7),(11123,1,8),(11073,1,9),(10693,1,10),(10825,1,11),(10763,1,12),(0x2372a3,1,51),(5092,2,2),(10514,2,3),(11901,2,4),(11619,2,5),(10185,2,6),(9740,2,7),(10705,2,8),(10341,2,9),(11057,2,10),(11140,2,11),(10711,2,12),(5568,3,3),(10718,3,4),(10271,3,5),(10906,3,6),(11757,3,7),(10409,3,8),(11608,3,9),(11292,3,10),(10413,3,11),(11488,3,12),(0x12df2b,3,13),(56296,3,16),(0x6007c,3,37),(46049,3,38),(0x39ca8,3,45),(0xee48e,3,53),(0x5fe51,3,58),(5117,4,4),(10833,4,5),(11484,4,6),(11138,4,7),(11292,4,8),(10941,4,9),(10244,4,10),(10724,4,11),(10499,4,12),(5958,5,5),(10947,5,6),(9947,5,7),(11594,5,8),(10122,5,9),(10148,5,10),(11232,5,11),(10322,5,12),(5018,6,6),(10666,6,7),(10362,6,8),(10717,6,9),(11318,6,10),(10932,6,11),(11715,6,12),(5775,7,7),(10211,7,8),(11483,7,9),(12087,7,10),(10993,7,11),(11373,7,12),(5451,8,8),(10586,8,9),(10728,8,10),(10883,8,11),(11168,8,12),(0x968ab,8,57),(5567,9,9),(11596,9,10),(11172,9,11),(11362,9,12),(5519,10,10),(10487,10,11),(11356,10,12),(5151,11,11),(11172,11,12),(0xe556d,11,52),(5089,12,12),(3020,12,43),(0x3e1ee,12,50),(55323,13,52),(0xb2cd8,14,36),(0x4c397,14,53),(0x8832e,15,57),(17650,16,43),(0x36b93,16,57),(0x19047,17,53),(0x3099f,18,53),(48946,18,56),(42562,18,57),(37665,20,25),(977,20,53),(0x1d3c2,20,56),(0x61e9d,20,57),(0x2b5d0,22,53),(12193,23,53),(14192,23,57),(63436,24,49),(0x3628f,24,51),(0x3c128,24,53),(0x93230,27,57),(36118,28,57),(0x78de2,29,36),(2656,29,43),(0x2d53c,29,52),(0x333e4,29,56),(0xabb50,31,36),(0x3c497,31,49),(0x28d26,31,51),(6712,34,43),(0x519bd,35,52),(72012,36,43),(11142,36,46),(0x44628,36,47),(0xf52cc,36,52),(0xfab23,36,54),(28276,36,58),(0x2962b,37,52),(0x4ccaa,37,57),(1442,40,43),(3520,40,44),(30533,40,46),(20294,40,52),(28764,40,56),(12510,40,57),(843,41,52),(24912,43,45),(2561,43,58),(0xd18bc,44,51),(0x7b278,45,53),(0xab453,46,51),(0xed70c,47,50),(0x8fc2b,48,52),(0x1a3e2a,49,53),(0x1026ba,50,53),(79540,50,58),(0x2ab9a,51,52),(0x2c728,51,56),(0x8bf72,52,54),(0x5032f,52,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(272,![4,32,-40,3,36,8,-36,-30,-19,-15,26,16,12]),(2075,![12,-12,20,0,-3,-3,-26,8,-4,-21,-13,3,40]),(364,![26,9,-20,25,-7,-39,5,40,-20,29,26,-9,18]),(0x21a7b,![4,-1,-4,0,0,0,-1,3,1,0,1,0,-3]),(87743,![0,2,-2,2,2,0,-1,-4,-1,1,2,0,-1]),(3540,![12,16,-10,-24,8,6,-18,11,-24,20,-8,-40,34])]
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
theorem conclusion : AffineWireTree.Solves t1382 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1382

namespace W113Vega13.C08.N1386
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1386
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1386.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x39e28,0x1000100111200,[.raw 2 0x1fdf57f 10 0x131020130012f012c06]⟩,⟨2,0x20825,0x10110201100,[.raw 2 0x3dd7f5f 12 0x13602030401340223020b06]⟩,⟨2,75407,0x110101001210,[.raw 2 0x35ddf77 21 0x138020d2b072a012602ac230a1a78183c0e02c50f]⟩,⟨2,19042,0x1101102111000,[.raw 2 0x175f57f 8 0x12c020c04013202]⟩,⟨2,69240,0x1001100111200,[.raw 2 0x1f5f57f 10 0x131012f012c06013002]⟩,⟨2,95146,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,30502,0x1101021011011,[.raw 2 0x177dd75 6 0x13702013602]⟩,⟨2,0x21ae3,0x1101201010011,[.raw 2 0x177ddf5 10 0x134020b040136020304]⟩,⟨2,94009,0x110110201100,[.raw 2 0x35d7f5f 12 0x136020b0203060134022304]⟩,⟨2,19972,0x1010012000111,[.raw 2 0x1df7fd5 8 0x132020c04012c02]⟩,⟨2,88473,0x1010210000111,[.raw 2 0x1df7fd5 8 0x12f022404012c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1386.length) := [(1043,0,0),(2009,0,1),(2769,0,2),(4792,0,3),(5487,0,4),(4882,0,5),(3549,0,6),(4111,0,7),(5586,0,8),(3281,0,9),(4068,0,10),(4424,0,11),(3660,0,12),(2759,1,1),(4735,1,2),(3739,1,3),(2632,1,4),(3643,1,5),(4562,1,6),(3815,1,7),(4759,1,8),(3586,1,9),(4146,1,10),(4877,1,11),(4445,1,12),(0xa75fd,1,18),(2077,2,2),(4008,2,3),(3043,2,4),(3166,2,5),(4070,2,6),(4854,2,7),(4045,2,8),(3391,2,9),(5061,2,10),(4331,2,11),(4709,2,12),(1698,3,3),(4262,3,4),(3230,3,5),(3835,3,6),(3665,3,7),(3585,3,8),(3956,3,9),(4034,3,10),(3538,3,11),(3500,3,12),(0x1cde61,3,13),(56737,3,38),(69584,3,43),(0x1412e3,3,44),(0x7650d,3,45),(0xc049c,3,46),(0x268886,3,51),(0x49bbe,3,54),(0x6161ba,3,56),(2704,4,4),(4849,4,5),(3286,4,6),(3293,4,7),(3266,4,8),(4138,4,9),(2443,4,10),(3381,4,11),(4914,4,12),(1675,5,5),(3845,5,6),(4550,5,7),(3354,5,8),(4090,5,9),(4042,5,10),(2866,5,11),(3901,5,12),(1989,6,6),(4302,6,7),(3943,6,8),(4168,6,9),(4361,6,10),(3891,6,11),(3729,6,12),(1444,7,7),(4099,7,8),(4139,7,9),(3029,7,10),(4175,7,11),(2277,7,12),(1288,8,8),(4631,8,9),(3978,8,10),(3272,8,11),(4234,8,12),(1761,9,9),(4287,9,10),(3915,9,11),(2986,9,12),(0x5b600,9,18),(0xc200d,9,52),(2040,10,10),(4554,10,11),(2190,10,12),(2016,11,11),(4446,11,12),(0x3969a,11,50),(0x31d990,11,53),(0xaad4a,11,54),(0x15f8bc,11,56),(2307,12,12),(62950,12,24),(0x38f7b,12,47),(0x5486e,13,36),(20738,16,43),(14849,18,43),(0x2f458,18,44),(0x967e7,18,55),(2173,20,43),(17600,23,29),(95401,24,29),(36804,24,34),(0x28775,24,35),(9864,24,40),(17537,24,43),(0x2afd5,24,44),(0xf4445,24,45),(75535,24,49),(0x9efdf,24,51),(59785,24,53),(0x27d2b,25,47),(0x2fb0c,25,52),(0x5b91c,29,49),(16,29,50),(0x3d8c9,29,51),(0x18759,29,52),(38428,29,56),(0x26351,31,53),(45050,31,56),(0x522b0,34,45),(12521,34,51),(0xe45e8,34,53),(0x94235,34,56),(0x18468d,35,36),(68356,36,43),(0x9334f,36,45),(0x11380a,36,53),(2570,40,43),(20820,40,44),(57863,40,46),(44268,40,54),(22832,40,56),(4038,43,54),(61539,44,44),(0x67229,44,52),(0x2ee7b,44,54),(97858,46,46),(65184,46,49),(34373,47,53),(0x99523,47,55),(0x189fb6,52,53),(0x1e1ee,52,55),(0x212c1c,54,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x1d061,![0,2,1,0,2,0,-1,-2,-1,-2,-4,1,4]),(359,![1,-18,-15,3,-16,-1,10,23,6,16,35,-10,-40]),(54463,![3,2,0,0,-2,0,-3,4,-4,1,2,-2,4]),(1351,![26,19,-2,5,-21,-3,-26,37,-37,14,22,-17,40]),(515,![7,34,3,-20,-32,35,29,5,-9,3,-40,5,-11]),(715,![14,-6,18,-8,16,-2,-14,-27,-9,40,-25,-24,6]),(210,![19,-10,10,-40,7,-20,8,-17,10,-19,3,9,-32]),(223,![32,18,22,-4,-26,22,10,-27,-21,6,-40,8,-5]),(35693,![0,4,0,0,2,0,-3,1,-1,-4,-2,1,4]),(330,![20,-40,20,5,-7,7,-19,22,-21,-37,11,20,-22]),(704,![40,7,-14,-13,-2,-27,8,16,-26,11,17,-17,8]),(950,![15,-30,-16,2,40,19,-16,-6,-5,11,-28,-29,2])]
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
theorem conclusion : AffineWireTree.Solves t1386 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1386

namespace W113Vega13.C08.N1387
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1387
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1387.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x1d7cb,0x10110201100,[.raw 2 0x3dd7f5f 12 0x13602030401340223020b06]⟩,⟨2,0x3c5ab,0x1000100111200,[.raw 2 0x1fdf57f 10 0x131020130012f012c06]⟩,⟨2,96224,0x1101201010011,[.raw 2 0x177ddf5 10 0x134020b040136020304]⟩,⟨2,43528,0x1101102111000,[.raw 2 0x175f57f 8 0x12c020c04013202]⟩,⟨2,36562,0x1001100111200,[.raw 2 0x1f5f57f 10 0x131012f012c06013002]⟩,⟨2,0x196b2,0x10110201110,[.raw 2 0x3dd7f57 12 0x1270201380135012c020c08]⟩,⟨2,20169,0x10120100100,[.raw 2 0x3ddf7df 6 0x13602013702]⟩,⟨2,84668,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,73663,0x1101021011011,[.raw 2 0x177dd75 6 0x13702013602]⟩,⟨2,40234,0x110101000112,[.raw 2 0x35ddfd7 27 0x536193505340a33061f041d021b02140412021023150138020304]⟩,⟨2,32643,0x1010012000111,[.raw 2 0x1df7fd5 8 0x132020c04012c02]⟩,⟨2,40539,0x1010210000111,[.raw 2 0x1df7fd5 8 0x12f022404012c02]⟩,⟨2,59667,0x110011000211,[.raw 2 0x35f5ff5 10 0x130020131012f012c06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1387.length) := [(877,0,0),(684,0,1),(518,0,2),(1312,0,3),(1269,0,4),(1579,0,5),(1486,0,6),(1307,0,7),(1307,0,8),(1514,0,9),(1031,0,10),(1279,0,11),(1305,0,12),(292,1,1),(1293,1,2),(1387,1,3),(183,1,4),(1722,1,5),(1586,1,6),(2020,1,7),(1497,1,8),(1126,1,9),(1481,1,10),(1159,1,11),(698,1,12),(779,2,2),(1343,2,3),(462,2,4),(1420,2,5),(1323,2,6),(1562,2,7),(1372,2,8),(1229,2,9),(1356,2,10),(1214,2,11),(1172,2,12),(0x36170a,3,3),(1419,3,4),(1040,3,5),(1027,3,6),(1032,3,7),(1110,3,8),(1023,3,9),(1138,3,10),(1150,3,11),(1141,3,12),(0x2f165b,3,13),(43012,3,16),(0x96371,3,29),(0x406ff,3,31),(0x59419,3,36),(36384,3,38),(0x110739,3,45),(0x1ca038,3,46),(0x27830b,3,49),(0x2862d9,3,54),(1073,4,4),(795,4,5),(1017,4,6),(1339,4,7),(1532,4,8),(1263,4,9),(1996,4,10),(1352,4,11),(1425,4,12),(681,5,5),(1318,5,6),(1098,5,7),(985,5,8),(1458,5,9),(767,5,10),(1105,5,11),(988,5,12),(701,6,6),(1072,6,7),(907,6,8),(1296,6,9),(815,6,10),(1125,6,11),(1050,6,12),(0x2a923,6,29),(363,7,7),(941,7,8),(1166,7,9),(751,7,10),(1145,7,11),(1504,7,12),(554,8,8),(961,8,9),(1114,8,10),(1188,8,11),(1229,8,12),(451,9,9),(799,9,10),(941,9,11),(876,9,12),(0xe5041,9,52),(610,10,10),(1286,10,11),(1605,10,12),(531,11,11),(1005,11,12),(0x9ac0c,11,25),(6379,11,43),(0x200c8,11,44),(0x2b472a,11,53),(405,12,12),(0x1ef08,12,43),(0x3b2c3,13,52),(13726,14,56),(1344,16,43),(0x1894b,16,45),(0x2a468,16,50),(0x41903,16,53),(372,18,43),(0x4d1d7,18,44),(72473,18,50),(0x61209,18,55),(23387,23,29),(0x1f0f1,24,29),(8520,24,40),(2607,24,43),(0xba0c2,24,45),(0x1ecb5,24,49),(0x6f271,24,51),(36222,24,53),(57805,24,56),(0x193e3,25,47),(0x1b0ea,25,52),(0x2f173,27,53),(0xde80a,29,36),(56174,29,44),(44245,29,45),(0x3bb15,29,49),(75222,29,50),(0x634ef,29,54),(22726,31,45),(0x83420,31,53),(97327,35,52),(5216,36,43),(0x123939,36,45),(0xf6854,36,46),(1247,40,43),(53407,40,46),(7910,40,50),(11077,43,44),(0x20800,44,44),(0x8a196,44,46),(0xcbf2a,44,52),(0x3b277,44,53),(19013,45,47),(0x51605,46,49),(0x2c6b8,46,54),(50907,51,55),(0x1d4fd0,52,53),(0x29a39,52,55),(0xfd39f,52,56),(0x12e38d,53,56),(0x83604,55,56),(0x381ae,56,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(156,![28,16,2,-2,-40,32,10,-1,-1,10,-36,-1,-13]),(47728,![1,0,-2,0,1,1,-1,2,0,-4,-1,3,0]),(941,![6,-39,-11,0,-24,-2,13,40,6,12,30,-1,-33]),(0x2643f,![0,1,-1,-1,-1,1,-2,4,-3,1,1,-2,4]),(579,![11,5,1,-7,-40,25,37,19,-20,25,-24,-9,-19]),(1469,![14,-4,5,-4,17,6,-2,-3,-22,-14,-40,28,15]),(23740,![0,4,1,0,-1,-2,0,-1,-1,3,0,1,2]),(881,![3,-40,-12,2,7,16,4,14,5,-28,-1,-13,-19])]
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
theorem conclusion : AffineWireTree.Solves t1387 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1387

namespace W113Vega13.C08.N1388
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1388
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1388.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x2a79a,0x1000100110200,[.raw 2 0x1fdf5ff 12 0x133020130012f012c020308]⟩,⟨2,98776,0x10110201100,[.raw 2 0x3dd7f5f 12 0x13602030401340223020b06]⟩,⟨2,0x303b8,0x110110201100,[.raw 2 0x35d7f5f 12 0x136020b0203060134022304]⟩,⟨2,0x1fe71,0x1001100110200,[.raw 2 0x1f5f5ff 12 0x133012f012c060130020304]⟩,⟨2,96581,0x1001100111200,[.raw 2 0x1f5f57f 10 0x131012f012c06013002]⟩,⟨2,67382,0x1101102111000,[.raw 2 0x175f57f 8 0x12c020c04013202]⟩,⟨2,34113,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,34194,0x1010012000111,[.raw 2 0x1df7fd5 8 0x132020c04012c02]⟩,⟨2,22591,0x1010210000111,[.raw 2 0x1df7fd5 8 0x12f022404012c02]⟩,⟨2,0x198cf,0x1101201010011,[.raw 2 0x177ddf5 10 0x134020b040136020304]⟩,⟨2,37212,0x110011000211,[.raw 2 0x35f5ff5 10 0x130020131012f012c06]⟩,⟨2,2286,0x110011001211,[.raw 2 0x35f5f75 12 0x1300203040133012f012c06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1388.length) := [(5831,0,0),(13418,0,1),(15059,0,2),(13717,0,3),(12925,0,4),(15616,0,5),(12426,0,6),(13566,0,7),(14459,0,8),(13270,0,9),(13627,0,10),(12511,0,11),(13805,0,12),(6308,1,1),(14636,1,2),(13638,1,3),(13363,1,4),(14741,1,5),(13024,1,6),(12680,1,7),(14378,1,8),(12900,1,9),(13927,1,10),(12963,1,11),(12823,1,12),(0x945b4,1,18),(0x1beb19,1,52),(6342,2,2),(13670,2,3),(14983,2,4),(13504,2,5),(14385,2,6),(14539,2,7),(12626,2,8),(14226,2,9),(12316,2,10),(14255,2,11),(15238,2,12),(6931,3,3),(13689,3,4),(13822,3,5),(13841,3,6),(0x4474df,3,7),(13823,3,8),(13827,3,9),(13856,3,10),(13865,3,11),(13830,3,12),(0x134b60,3,16),(0x1ecf2,3,24),(0x63b0e1,3,36),(0x218e4f,3,37),(0x6edaa,3,39),(95545,3,40),(1137,3,41),(0x1ea10b,3,44),(0x7812e,3,45),(0x2517c,3,46),(6847,4,4),(13929,4,5),(12439,4,6),(12335,4,7),(14515,4,8),(12653,4,9),(14117,4,10),(13557,4,11),(13440,4,12),(6254,5,5),(15188,5,6),(13389,5,7),(12654,5,8),(14374,5,9),(12769,5,10),(14776,5,11),(14304,5,12),(6823,6,6),(14060,6,7),(14361,6,8),(13918,6,9),(14239,6,10),(12681,6,11),(12839,6,12),(6435,7,7),(14795,7,8),(13530,7,9),(15652,7,10),(13182,7,11),(11061,7,12),(0x39271d,7,55),(6588,8,8),(14738,8,9),(13896,8,10),(14537,8,11),(14492,8,12),(5994,9,9),(14804,9,10),(13778,9,11),(11801,9,12),(7589,10,10),(14036,10,11),(13465,10,12),(6542,11,11),(14101,11,12),(76087,11,13),(0x2da152,11,44),(0x72e78,11,45),(0x36c3b,11,50),(0x61198,11,53),(6743,12,12),(0x2dd2c,12,44),(39109,13,16),(0x7380c,13,24),(2118,13,34),(0xa862c,13,36),(20061,13,40),(0xce4cf,13,55),(5221,16,43),(0x96914,16,46),(0x6d273,16,53),(40758,18,25),(18651,18,43),(18389,18,44),(0x1f79f,24,25),(28458,24,43),(0xd5357,24,44),(0xb7813,24,45),(0x973e6,24,49),(62190,24,52),(0x1f997,24,53),(0xda252,24,55),(0x2b046,25,34),(0x2f587,25,47),(0x908d4,25,52),(0x8ef56,29,36),(0x57102,29,55),(17492,31,31),(41280,31,53),(0x5cf09,31,55),(0xa41ad,34,45),(0xa1ffd,34,51),(0x38146,34,53),(0xc1492,35,52),(34687,36,43),(0x16dcd1,36,46),(0x1ec83,36,47),(0x14931f,36,50),(0x163134,36,53),(0x17871a,36,55),(201,40,43),(9226,40,45),(44846,40,46),(17579,40,50),(14111,40,53),(49581,43,44),(10862,43,52),(0x10c703,44,44),(0x23144,44,47),(0x107c84,44,52),(0x1e98b8,44,55),(0x42be0,45,52),(0x13374c,46,52),(0x2c3eb,46,55),(52465,52,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1591,![0,7,-19,0,-8,9,21,34,6,-40,8,12,-24]),(2430,![40,33,-28,0,23,-38,30,23,-32,25,-19,28,27]),(906,![10,16,17,0,-39,30,40,9,-21,2,-37,-13,-14]),(254,![9,3,18,0,15,8,-18,-39,-10,-7,-37,7,40]),(521,![18,32,-19,0,2,-32,26,-23,13,40,3,-24,13]),(1269,![25,-9,19,0,-12,-22,10,-40,6,-24,11,13,-35])]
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
theorem conclusion : AffineWireTree.Solves t1388 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1388

namespace W113Vega13.C08.N1392
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1392
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1392.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0xb4363b9de421ee2149f3ca,0x1101001010021,[.raw 2 0x177ddfd 6 0x13802012702]⟩,⟨2,0x247c9861de6845c9ed17be,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0xf185088d4d67a23e445c8,0x101101211001,[.raw 2 0x375dd7d 23 0x3a92c0b2b062a3c1f0a1c0a1a32163c1203c211013702]⟩,⟨2,0x6387f4eaf48ebf0368af9a,0x1000100121100,[.raw 2 0x1fdf75f 30 0x13102643932374b327d2c012b01283223281d0a1b0a191e183c0d01c819]⟩,⟨2,0x155d38cc2d64b30ac010a4,0x1000100111200,[.raw 2 0x1fdf57f 21 0x1310205390532052c0a23021d021b0218040e0f11]⟩,⟨2,0x2baddeb967f44b9350daa0,0x100100111200,[.raw 2 0x37df57f 8 0x12e02012f020604]⟩,⟨2,0x1a18052d7abcb058a05c22,0x10110101120,[.raw 2 0x3dd775f 6 0x12702013802]⟩,⟨2,0x48a880bc53f8f2015bbee0,0x110011000211,[.raw 2 0x35f5ff5 8 0x130020131020904]⟩,⟨2,0x63edc87fee3b6a9b21132,0x1110010001211,[.raw 2 0x15f7f75 14 0x139020c0401330132012c020908]⟩,⟨2,0x3057bde7e54bef7419153c,0x210010001111,[.raw 2 0x3df7f55 13 0x1390201380133012c01250209]⟩,⟨2,0x15946acdf4c5e46ed7cf68,0x101101011021,[.raw 2 0x375dd7d 10 0x1390134012c06013702]⟩,⟨2,0x3e077efc0f55db78cae0da,0x1010010201110,[.raw 2 0x1df7f57 11 0x12d02192c012b012a1907]⟩,⟨2,0x390c7584c5b65bbef9972,0x1110001000211,[.raw 2 0x15fdff5 19 0x135020c0405390a320a2c0a22021d08180f0d]⟩,⟨2,0x16d86f6b1acff0ff72e8d2,0x1012010000111,[.raw 2 0x1df7fd5 6 0x12f02012c02]⟩,⟨2,0x1d0b7a2e176c2d37cd2a9a,0x1010012000111,[.raw 2 0x1df7fd5 8 0x132020c04012c02]⟩,⟨2,0x221e04a8fe623c1e7da48,0x1010210000111,[.raw 2 0x1df7fd5 8 0x12f022404012c02]⟩,⟨2,0xe31b23b9cad85b0aeec3e,0x10110121100,[.raw 2 0x3dd775f 11 0x12b192701261907013802]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1392.length) := [(0x949135fa70f92a4406304,3,27),(0x3842e542cf630f39c7a2a4,3,38),(0x259d590886c03faa2643aa,3,41),(0x270f26feb156264dfe73b6,7,43),(0xcad145e1c948fe14d9de04,13,54),(0xd5fc990acdd31946ac7b6,14,45),(0x4d78d0602ea2c976ff008e,14,49),(0x567282ecf9b7669cf76d08,16,36),(0x324469f69dabd3fea8065e,16,53),(0x20fb11e585c3fa40d3f0b2,16,55),(0xa778c5bc62a7ec2d693ea0,16,57),(0x3566b0162f925ae7459294,17,51),(0xf39b1ab1a476c669fa0b9e,18,44),(0x3d68fd12e972eb1bb5c520,19,36),(0x2c77d89edcd7be982ee54c,20,20),(0xc8e1888fd04b42dad261a2,20,47),(0xfd29011886bd605f178d8,22,25),(0xe79031bbfb317ae815b3aa,22,50),(0x8cd77b62705c164611c68,23,29),(0x1838c2144dda58c755babc,23,34),(0xb93d06a4eee99fd5b870e6,23,44),(0xa4b80aeba62bef9f0ae18c,23,57),(0x5d9aed632458c3bbda580,24,24),(0x20c995d70b531f9cf48a,24,38),(0x9d66920c2274f8509be42,24,40),(0xb2563aa3c1f3f82ba97958,24,45),(0x16a4c5c6172375a7f5eb0ca,24,49),(0x1e841013f11b9acf4dda22,24,54),(0x3be427d5dc6dfeeeb6684,25,25),(0xca799d6906aac647ef9c,25,29),(0xa91482a9ff9d8c2a7f4d4,25,42),(0xf0e386822180c245e66b44,27,50),(0x696ea49fd04710175ac5c0,29,36),(0x86a0eb52f85a6b4eadbd4,29,38),(0x32e25d38f3a4d39e091ea,29,40),(0x8465c34f2a1f6f5ce6d414,29,44),(0x2fa8788fa62f725569fa1e,29,50),(0x83ee55a26cbd22a1552c8,29,52),(0x34e93e5612d1c85a7fa242,29,54),(0xac5ba998158ceff38c3604,30,36),(0x93cf551d251c6ce00e4908,30,44),(0x50aabca3e4e6db7b3f07e0,30,53),(0x2573866d937dbf1608f1b0,30,56),(0x1c024171864ce054f75e58,30,57),(0xda250eef56449d18146394,31,44),(0x7728ad7eb7156038e78dc2,31,53),(0x932dce05504d2c252dc2c8,31,57),(0x1ad23652b09ca543345048,32,56),(0x23859f2ce9d85d454f6ba2,34,40),(0xc71bf668ca822e34a2f3e,36,41),(0x224efadf699e12ba60e422,36,42),(0x24ed0744abf44053f429e6,36,43),(0x29785acb6c078929ce61ff0,36,57),(0x6c71e0a8bc30188753be9,37,43),(0xaf1bba3a719f3d9cd0db,38,43),(0xb11e19e36a5437b664a72,39,40),(0x4cbc7610a96d5b07c04aa,39,42),(0x5a8e618ca1571c8c9e22,40,40),(0x1c8e05f352aeedc5ea878,40,43),(0xc925bb9a1ad1222ec4717,40,44),(0x2d2a61dff2956fa5938470,40,50),(0x1988710acec5d10b761b5d,40,57),(0x329bb175a35fea82e38ea,42,44),(0x99d5f059dfbe73bcaf892,42,50),(0xa3b51cfd84b88b77956b,43,50),(0x5b551586401e30b913736c,43,56),(0x1016494591f8874e437f91,43,57),(0xe2f64a19d30b3eb4b886a2,45,47),(0x8440436964ebabb0fc8073,45,57),(0x61766887e3a8409737eb92,46,49),(0x109dbbb3bd79c83c3a7f722,46,51),(0x1f6d5ddc5dec507c5017024,46,53),(0x156f7930c3fe1c5ef70a083,49,57),(0x2c9cadb4261973d00041c4,51,56),(0x137e1b10bd94e8e3fcaff0e,54,55)]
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
theorem conclusion : AffineWireTree.Solves t1392 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1392

namespace W113Vega13.C08.N1393
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1393
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1393.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x49624,0x1101001010021,[.raw 2 0x177ddfd 6 0x13802012702]⟩,⟨2,79692,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0x1cd25,0x101101211001,[.raw 2 0x375dd7d 23 0x3a92c0b2b062a3c1f0a1c0a1a32163c1203c211013702]⟩,⟨2,0x2a142,0x1000100111200,[.raw 2 0x1fdf57f 8 0x131020130020904]⟩,⟨2,0x1ad0d,0x1001100111200,[.raw 2 0x1f5f57f 8 0x131020904013002]⟩,⟨2,60632,0x10110101120,[.raw 2 0x3dd775f 6 0x12702013802]⟩,⟨2,12847,0x110012001111,[.raw 2 0x35f7f55 8 0x130020304013902]⟩,⟨2,99598,0x1010012000111,[.raw 2 0x1df7fd5 8 0x132020c04012c02]⟩,⟨2,4974,0x1010210000111,[.raw 2 0x1df7fd5 8 0x12f022404012c02]⟩,⟨2,41434,0x10110121100,[.raw 2 0x3dd775f 11 0x12b192701261907013802]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1393.length) := [(2711,0,0),(6187,0,1),(6699,0,2),(7437,0,3),(6623,0,4),(8330,0,5),(7884,0,6),(6997,0,7),(8134,0,8),(7478,0,9),(7073,0,10),(7701,0,11),(6249,0,12),(3316,1,1),(7260,1,2),(7103,1,3),(7146,1,4),(7229,1,5),(6537,1,6),(7027,1,7),(7802,1,8),(6911,1,9),(6906,1,10),(6890,1,11),(6771,1,12),(2983,2,2),(6845,2,3),(7456,2,4),(7272,2,5),(7843,2,6),(6096,2,7),(7645,2,8),(7135,2,9),(6828,2,10),(6921,2,11),(6441,2,12),(3478,3,3),(7296,3,4),(6964,3,5),(6778,3,6),(6942,3,7),(6845,3,8),(0x74643,3,9),(6783,3,10),(6742,3,11),(7091,3,12),(0x34c3a,3,15),(0x20e6f,3,16),(0x437a2,3,24),(0x98d1e,3,29),(0x3f32bb,3,34),(0x1be09,3,40),(0x17a402,3,46),(0x18d15e,3,47),(0xf501d,3,54),(3369,4,4),(6538,4,5),(7027,4,6),(7464,4,7),(6268,4,8),(6977,4,9),(7578,4,10),(7110,4,11),(8450,4,12),(3881,5,5),(5642,5,6),(7763,5,7),(5864,5,8),(6787,5,9),(6945,5,10),(6502,5,11),(7348,5,12),(3157,6,6),(7827,6,7),(7028,6,8),(6566,6,9),(7799,6,10),(6539,6,11),(6713,6,12),(3115,7,7),(7579,7,8),(7357,7,9),(6135,7,10),(7165,7,11),(5936,7,12),(0x15ef20,7,18),(60126,7,57),(2820,8,8),(6641,8,9),(7266,8,10),(7625,8,11),(7792,8,12),(3456,9,9),(7313,9,10),(6351,9,11),(7239,9,12),(5279,9,40),(28783,9,43),(0x4d7655,9,57),(3015,10,10),(7624,10,11),(6035,10,12),(3503,11,11),(6159,11,12),(28423,11,43),(0x9f8b9,11,50),(0x6c2c3,11,53),(3608,12,12),(63407,13,18),(6005,14,43),(26204,17,43),(0x46ae1,18,44),(0x27a2b,18,45),(0x3e384,18,46),(0x77778,18,50),(56215,23,29),(26612,24,24),(0x5301d,24,35),(10272,24,38),(13833,24,43),(0xb65f0,24,45),(509,24,47),(76172,24,50),(20793,24,53),(6188,29,36),(12177,29,40),(2295,29,43),(71061,29,46),(0x331f1,29,49),(0x34fdc,29,50),(0x72d00,31,44),(69677,31,46),(0x89ef7,31,50),(0x39185,31,53),(0xe9850,34,53),(92088,34,57),(0xbe6c9,35,47),(0x8607a,36,39),(0x25ed4,36,44),(0x23d2d1,36,46),(357,38,43),(20974,39,40),(4876,40,43),(15022,40,44),(15780,40,46),(22928,40,50),(11377,43,46),(27429,43,51),(0x21e2f,43,56),(14468,43,57),(0xb2fdc,44,44),(0x1bcb51,44,53),(0x2223c,44,56),(0x1052bf,44,57),(0x2380a,46,52),(35184,46,53),(97548,46,54),(0x15b4f8,47,50),(39208,49,54),(0x5ba7f,52,55),(0x4c1de,54,54),(0x4d0fe,56,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(86,![3,-11,9,-12,-6,-12,13,-9,13,-7,17,27,-40]),(794,![27,-5,-5,0,-25,33,-1,21,1,-2,1,4,-40]),(469,![4,23,-23,0,0,6,-12,1,5,-40,4,37,14]),(20,![1,-14,7,0,2,-40,27,15,22,-13,10,18,-22]),(227,![27,3,39,0,-23,-29,-34,40,-32,-13,25,-10,25]),(457,![12,19,11,0,-29,19,10,-6,5,21,-8,-19,-40]),(1533,![6,-6,0,0,-12,-7,24,17,9,-32,-1,40,-26]),(21,![1,-14,23,0,15,-6,13,-11,-19,22,-40,19,-1]),(33,![7,40,-10,0,-27,1,16,-3,-33,2,0,17,31])]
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
theorem conclusion : AffineWireTree.Solves t1393 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1393

namespace W113Vega13.C08.N1394
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1394
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1394.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x2c969,0x20110101100,[.raw 2 0x3fd775f 32 0x1380201af3702933664354b334b2f012b062805263223641d0a160a0d02de19]⟩,⟨2,41471,0x1001100111200,[.raw 2 0x1f5f57f 10 0x131012f012c06013002]⟩,⟨2,0x3f7a8,0x1000100111200,[.raw 2 0x1fdf57f 10 0x131020130012f012c06]⟩,⟨2,11641,0x1101102111000,[.raw 2 0x175f57f 13 0x1360131012c01250209013202]⟩,⟨2,0x2943a,0x1121001010011,[.raw 2 0x177ddf5 32 0x1af3702933664354b334b2f012b062805263223641d0a160a0d02de19013802]⟩,⟨2,37483,0x110110201100,[.raw 2 0x35d7f5f 10 0x138020b040134022304]⟩,⟨2,0x23d5a,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,71801,0x1010012000111,[.raw 2 0x1df7fd5 8 0x132020c04012c02]⟩,⟨2,29179,0x1010210000111,[.raw 2 0x1df7fd5 8 0x12f022404012c02]⟩,⟨2,13446,0x110001000211,[.raw 2 0x35fdff5 24 0x13502012a0229032614210a1f1e1a66180a140a12029813]⟩,⟨2,36542,0x110011000211,[.raw 2 0x35f5ff5 10 0x130020131012f012c06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1394.length) := [(477,0,0),(59,0,1),(984,0,2),(1501,0,3),(1502,0,4),(1671,0,5),(1539,0,6),(1348,0,7),(1519,0,8),(1477,0,9),(1236,0,10),(1769,0,11),(1223,0,12),(1127,1,1),(1173,1,2),(1426,1,3),(873,1,4),(2024,1,5),(1082,1,6),(7,1,7),(2114,1,8),(1258,1,9),(1321,1,10),(1134,1,11),(956,1,12),(0xb42bc,1,56),(638,2,2),(1287,2,3),(1032,2,4),(1203,2,5),(1665,2,6),(1305,2,7),(1519,2,8),(1173,2,9),(1216,2,10),(1678,2,11),(847,2,12),(388,3,3),(1439,3,4),(1106,3,5),(1200,3,6),(956,3,7),(1142,3,8),(1192,3,9),(1121,3,10),(1273,3,11),(1096,3,12),(0x77f40,3,29),(2219,3,43),(521,4,4),(1135,4,5),(1385,4,6),(2102,4,7),(973,4,8),(1565,4,9),(1718,4,10),(1007,4,11),(2023,4,12),(454,5,5),(1078,5,6),(1444,5,7),(1043,5,8),(1073,5,9),(1467,5,10),(725,5,11),(1498,5,12),(463,6,6),(1533,6,7),(807,6,8),(1163,6,9),(955,6,10),(1370,6,11),(1490,6,12),(241,7,7),(1415,7,8),(1409,7,9),(536,7,10),(1936,7,11),(126,7,12),(0x1307e4,7,18),(8718,7,40),(0x12f63c,7,56),(399,8,8),(1254,8,9),(1395,8,10),(642,8,11),(1842,8,12),(275,9,9),(1007,9,10),(1732,9,11),(1224,9,12),(0x5d710,9,44),(0x1c62c9,9,52),(455,10,10),(1313,10,11),(909,10,12),(397,11,11),(1387,11,12),(0x8446a,11,53),(72,12,12),(84596,12,43),(96867,13,52),(0x6f261,15,54),(9811,16,54),(0x99caf,16,56),(31589,18,29),(0x682f6,18,44),(60703,18,46),(0x57670,18,50),(0x2406d,18,54),(48014,19,54),(0x20cb9,20,54),(20809,23,29),(26860,24,43),(0x37798,24,44),(0x65c94,24,45),(0x6e633,24,49),(0x43456,24,53),(0x40c12,24,54),(0xc40e2,24,55),(0x1e3fc,25,34),(87458,25,47),(0x24ff2,25,56),(0x899cc,29,36),(4629,29,40),(716,29,43),(0x640bc,29,49),(8605,29,52),(93064,29,54),(0x4cf8b,31,44),(0x4adf4,31,50),(0x962c5,31,53),(0x5b679,34,36),(0x513eb,34,45),(0x19bf9,34,49),(0x8024a,34,50),(0x159b6e,34,53),(0x107227,34,54),(0x19dd7d,34,56),(51152,36,43),(0x791d3,36,45),(0x208296,36,46),(0x6d635,36,53),(0x1850b2,36,55),(5176,37,43),(337,38,43),(2398,40,43),(45856,40,46),(10485,40,47),(21665,40,50),(35449,41,54),(1515,43,49),(832,43,52),(9708,43,54),(0x41dd3,44,44),(0xb5417,44,52),(0x19a109,44,56),(0x4c0a8,46,51),(0x39b23,46,52),(0x24a80,47,50),(0x63536,47,54),(0x67786,50,52),(0x138731,51,54),(0x442ae,52,55),(0x187b0f,54,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(50867,![4,2,0,0,-3,4,1,1,0,0,-4,0,-2]),(1260,![1,6,-7,0,7,-1,-11,11,4,-40,-5,26,12]),(299,![10,-40,12,-1,1,-12,14,27,-14,8,-8,20,-6]),(243,![11,12,-32,2,-7,-23,40,19,25,-12,24,-6,-28]),(2023,![13,26,12,3,-27,-19,-8,40,-25,4,17,-22,37]),(1973,![4,7,1,-40,-4,-6,4,-8,-5,3,3,11,1])]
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
theorem conclusion : AffineWireTree.Solves t1394 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1394

namespace W113Vega13.C08.N1397
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1397
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1397.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x1294e1bd081582c03581c,0x1101001010021,[.raw 2 0x177ddfd 6 0x13902012702]⟩,⟨2,0x56d0d0017df106bf5536,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0x1335d47004fcd04783d0,0x101101012001,[.raw 2 0x375ddfd 6 0x13702012d02]⟩,⟨2,0x8eb3b4a8dff369c9e5c8,0x100100111200,[.raw 2 0x37df57f 8 0x12e02012f020604]⟩,⟨2,0x3b0cdc16d0ec7101dae2,0x10110101120,[.raw 2 0x3dd775f 6 0x12702013902]⟩,⟨2,0x24deca7b14477a16122c,0x101101011002,[.raw 2 0x375dd7f 11 0x13702192d012b012a1907]⟩,⟨2,0x50b84435a06c3c1a66e,0x111011021011,[.raw 2 0x3575f75 32 0x7843801af307d2f0b2b102805a3271426141f141b281601dc0d07b617013302]⟩,⟨2,0x30b0c5794b4ca699aab2,0x1001110111200,[.raw 2 0x1f5757f 26 0x12a01290128032614210a1f1e1a66180a140a13029815013502]⟩,⟨2,0x14a4c6930d0744e52a02,0x1101100111002,[.raw 2 0x175f57f 10 0x1370222020c06013202]⟩,⟨2,0x9d91035604e8cdadee16,0x1000100111200,[.raw 2 0x1fdf57f 8 0x131020130020904]⟩,⟨2,0x50d38cd60d685dd0fd36,0x1012010000111,[.raw 2 0x1df7fd5 6 0x12f02012c02]⟩,⟨2,0x7d073d69e844f17e230,0x110001000211,[.raw 2 0x35fdff5 26 0x13502012a01290128032614210a1f1e1a66180a140a13029815]⟩,⟨2,0x63b520c1a62e55b13792,0x110011000211,[.raw 2 0x35f5ff5 8 0x130020131020904]⟩,⟨2,0xae64d90e9fd1437948c,0x10110121100,[.raw 2 0x3dd775f 11 0x12b192701261907013902]⟩,⟨2,0x36cc52589337c56e2394,0x1010010201110,[.raw 2 0x1df7f57 11 0x12d02192c012b012a1907]⟩,⟨2,0x13d09c236823fa7919ca,0x1010112100100,[.raw 2 0x1dd77df 10 0x1320131012506013802]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1397.length) := [(0x268f9cb9cd05ee948590,11,43),(0x7fc552fdcf93b3463c94,12,43),(0xb74d48acbb19c8b6214,13,40),(0x111fd9bbae016db26b1e4,13,45),(0x7799ea51c7b111ffe9ca,13,49),(0x216c57d94f56cf7e52cc6,13,51),(0x1744942e63505d1469fee,13,56),(0xa0ad65d3defe5005e5a,15,40),(0x8123832f575ab50966e0,16,16),(0x11b1440256817ec57e23c,16,53),(0x576f5a8d2af15dd0ce6,16,56),(0x10c4dec6ecddc10f8f99c,18,34),(0x99a1d4ad6528366aa9ce,18,44),(0xcf384cf3c8b43dda3e0c,20,20),(0x1116d4af7f59aef3fc2c,20,25),(0xfdaa121f4260fd8c57a6,20,45),(0x45fe2a2c2869a60ae772,20,50),(0x2608479c1f5698686d8c,22,24),(0x154705f4f58eba9d8f22c,22,50),(0x352c70af39cd21a3990,23,29),(0x3b57461c2833510181e8c,23,34),(0x1ce55ebc846006039524e,23,44),(0x3814be9997fe109e34b4,23,56),(0x904d01899ecd0965b52,24,40),(0xeee225fd55d8aa7b02e6,24,45),(0x20336d23137ecb44234ee,24,49),(0xc7c0b0cf770e13d8a94,24,52),(0x352c70af39cd21a3990,25,25),(0x15ea4328cf8b66ac87e4,25,37),(0x48eb1581379080b5028,25,42),(0x51fbd5a22de1a04ac5c,25,55),(0x3e06cf3969389e03ca4,27,40),(0x6d94f77d0220dc5d49c4,27,50),(0x3d6305f1b7258a490b48,27,51),(0x90dd78f752ae76a8330,29,40),(0x690e6c6d029eae659fd2,29,49),(0xf9083ab90556aae8ba60,29,51),(0xb52ac026273b6f317750,29,55),(0x28fb576ecfc63ceabb704,30,36),(0x3a70534c82a6d6ce81a6,30,53),(0xa397e011964371a5eaec,30,55),(0x15a6976efebc1db9737e,31,40),(0x1f87279a0917e5c9e866,31,50),(0xa08aa20e83460d3cbd58,31,53),(0x1396b2ba2c96af4d51c4e,31,56),(0x27a0879d5c9ec367ba5a,32,46),(0xa3393100f3b7c4c7bcd4,33,56),(0x2110353967b792186e046,34,51),(0x17505d6d24a4a14cd1a4,36,43),(0x924b22bc17fb4868630da,36,46),(0x6a0bb9db46b52eab6f,38,40),(0xc98dfacff789d1cac0,38,43),(0x125d841a3048470533db,38,51),(0x26c256fc775f22e5591d,38,56),(0x235ce8ac56a5582d5672,39,40),(0x3c18418e17c3ea2e74177,39,53),(0x4b1d5848bd34ce2ff0,40,40),(0x1b87dc4a4a8871c8f52,40,43),(0x17495ed6a9c24feb22eb,40,47),(0x245f68038eae0140c284,40,50),(0xf89278b1b5ea4f6c656,41,55),(0x1c45019fd44198c51623,41,56),(0x11d46c78ef502e8ae5dd,42,44),(0x69e2e2ab041aca46a3d4,42,50),(0x56d03acaa5cfb9cc3b,43,43),(0x2426dd568a3bfa93582a,43,45),(0x11c615b9300c5a266d61,43,46),(0x26fc188d31b0aae7077,43,53),(0x1b4fe86a07b7a9fb1fb4,43,54),(0x30db0e415463e6b62c6e,43,57),(0x1182141ccfc87549462b5,44,44),(0x166ee2a46cf77477f7b73,46,46),(0x23a308371f4ac69a03f9,46,51),(0xe664672c9d956bd6d12a,46,53),(0x425c20e4eed9f5ea781ca,50,55),(0x454ef90f1cce99bd44b9,52,56)]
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
theorem conclusion : AffineWireTree.Solves t1397 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1397

namespace W113Vega13.C08.N1398
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1398
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1398.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 25 → CachedRows.Data := ![⟨2,0x28a71a0f2499f9ff42bd5d6,0x1101001210011,[.raw 2 0x177ddf5 25 0x5380a36053505333c23021a12130211020e060d4115013902]⟩,⟨2,0x1fe6bf5537e446e53d7c100,0x1121001010011,[.raw 2 0x177ddf5 28 0x7d3832364b357d334b2f642d042801263225281d140d01af17013902]⟩,⟨2,0x128ec0fb95a99328af188e6,0x10110102100,[.raw 2 0x3dd77df 6 0x13902013602]⟩,⟨2,0x24004ff6be42be7391deb1e,0x10110201100,[.raw 2 0x3dd7f5f 25 0x1390205380a36053505333c23021a12130211020e060d4115]⟩,⟨2,0x1a11af54f0156cc1eeb76ae,0x20110101100,[.raw 2 0x3fd775f 28 0x139027d3832364b357d334b2f642d042801263225281d140d01af17]⟩,⟨2,0x11cd93b6fb15325444647ee,0x111011020011,[.raw 2 0x3575ff5 25 0x1e39143805320f2e1423061d061b04190218160d3215013102]⟩,⟨2,0xf39bf1cf337f1f00f715f2,0x101102111000,[.raw 2 0x375f57f 8 0x12c020132020c04]⟩,⟨2,0x3769ab37769b69c91343e1e,0x1100100111200,[.raw 2 0x17df57f 10 0x12e020c040132020904]⟩,⟨2,0x1888a5d8b31a3c561af66a,0x100100111200,[.raw 2 0x37df57f 8 0x12e02012f020604]⟩,⟨2,0x1137d55354b84d7b8891bde,0x101100111200,[.raw 2 0x375f57f 10 0x12e0209040132020c04]⟩,⟨2,0x90eb5c06194ead5fc62b10,0x100101111200,[.raw 2 0x37dd57f 8 0x12e020604012f02]⟩,⟨2,0x10cdab8a3e4fa3295d38754,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0x1c5ab124a1afe5b04046b9e,0x1110011000211,[.raw 2 0x15f5ff5 14 0x130020c04013901380133020908]⟩,⟨2,0x21656ca781bf9e1b4ba6334,0x1000100121100,[.raw 2 0x1fdf75f 25 0x131021e39143805320f2e1423061d061b04190218160d3215]⟩,⟨2,0x7e049cf951d66741f1851c,0x101101012001,[.raw 2 0x375ddfd 6 0x13702012d02]⟩,⟨2,0x133d814a4c660f907a15ff2,0x100121100,[.raw 2 0x3fdf75f 28 0x13901380133061936012a0329032614210a1f141a0a165e0d028413]⟩,⟨2,0x715155ea033e92343992c4,0x110121100,[.raw 2 0x3fd775f 34 0x139013801330207087d3832364b357d334b2f642d042801263225281d140d01af17]⟩,⟨2,0x20a2becf37ad80528ff977a,0x110011000211,[.raw 2 0x35f5ff5 8 0x130020131020904]⟩,⟨2,0x31a2a4b3d5c4df042acce,0x101201111000,[.raw 2 0x377d57f 8 0x12c02012f022404]⟩,⟨2,0x1b11226b1a0bc4606bd1bcc,0x101002011011,[.raw 2 0x377fd75 10 0x1380201320131012506]⟩,⟨2,0x498cb1e83018498d69c8de,0x1010110000112,[.raw 2 0x1dd7fd7 10 0x12f0224040137022304]⟩,⟨2,0x4d06ed4a3b3b1f550bbdd4,0x10210001111,[.raw 2 0x3df7f55 16 0x1390138012f02240801380133012506]⟩,⟨2,0x10caf7974a1f1ff921f9ab6,0x1010010201110,[.raw 2 0x1df7f57 11 0x12d02192c012b012a1907]⟩,⟨2,0x15a7fd18fc8e596675bd1ee,0x10010201111,[.raw 2 0x3df7f55 25 0x283914381435012b021e08190a1608102d1101380133012506]⟩,⟨2,0x1b14c8d2def4b574453e522,0x1001001210011,[.raw 2 0x1f7ddf5 10 0x1340223040139020b04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1398.length) := [(0x16f7ad4ddec765e1592fbc,7,43),(0xe95cd8606243a91901324e,13,40),(0x9a1b5569fc1e43d2b13cb66,13,54),(0x37983abff7bb715f74aa358,16,16),(0x6401ffdc4bde7c5dc7450c,16,31),(0x92fbd5d81b358fc86a70a8,16,32),(0x24fbc45895bbf080a4e142,16,40),(0xd3d3ebef260f9b3c587f6a,16,43),(0x11a7cb7cb4b3be05ea8d4a6,16,46),(0x733ce59ff527f836778ac2,16,49),(0x89e52e3724ec5b6991d73c0,17,51),(0x1618de581e1032f14c51532,17,56),(0x29ec764d276a0dd6c4bef14,18,25),(0x2f69165938c23e721be84e4,19,54),(0x570e319d53d4d537a111d18,19,55),(0x44b72f5ef34471e0753602c,20,20),(0xd723f12addcb54afb828c8,22,24),(0x9c82981d670bfd5cf62b99c,22,50),(0x1ed1029363b9a54b8492b5e,22,52),(0x96cd3f926913968121f36d8,23,34),(0xde58c1a00af6b34a18ce94a,23,56),(0x60c32ca288fde2f8754450,24,40),(0x6224602d59b90ad3620a02,24,43),(0x57bd3c67214a6576ed212b2,24,45),(0xe2a2abd4067d2468732588,25,25),(0x9402edfd980ed2812cd878,25,42),(0x17a0d2dfaab7b6c7b0716a,26,51),(0x2467bf67d2cc3a96564014,27,40),(0x277f30a7ac9b7dd15ff3c6c,28,36),(0x19bcaec885bc9baeb03f0e,29,38),(0x28592a4c40dceb3c16ef44,29,40),(0x12638f52d1bdae9763a39e0,29,52),(0x25341110f6772fdfadc1156,30,44),(0xa6f4a7eb9428cc64ec9a6,31,46),(0x162371f1d5027a5f40773f2e,31,53),(0x31e1c4337c316b07a70f096,31,56),(0xccbe4ee515666f92adf0e20,32,55),(0x2ed7a5a0443597fc1fcadae,33,56),(0x255b1de2b188e7898ff544,36,38),(0xbd07b4d6b769f32dc1e8d6,36,41),(0xb3b6a0175fb21748847996,36,43),(0x17ff9bff65e48778fe0bff3,38,51),(0x1a9ffd04a91fff3f2a7bb45,38,56),(0x19a1d116442065696cc17a9,38,57),(0xb66947386ff5d3245304f,40,43),(0xc21983852953a42adc179,40,47),(0xa4fa5edc6f6dfd66f76112,40,50),(0x187bee7692f61696280f94,40,51),(0x204eed44714241992c558e2,40,57),(0x11e32412467bb60ecadcf0b,41,50),(0x32b66d58df7f98dbf44296,41,51),(0xfbfd79de8ce504dd93c271,41,53),(0x4157c2facfd14b1b5da6e3,41,55),(0xec4ca4995b0be6f741492c,41,56),(0x93658df155f4e1d1a661a9,41,57),(0x67de573f4e3bc90f99a37e,42,50),(0xf24a65536d763dc67c8304,42,51),(0x155524751ac40041f85f9b1,42,52),(0x35c8fc4ab772d52bee0a32,42,53),(0x15171d824f6bcd1112ba820,42,56),(0xa7c26f71f744e7921a06e7,42,57),(0x6dca8a8a7f50f7c5c4311,43,43),(0x96e5ef38d6ccb033aa7ae0,43,51),(0x15198dfe04c73ca3b109318,43,54),(0x2ee1e6bc83ad96729b779a0,46,46),(0x530b7e188e0060d4fd5b769,47,47),(0x132bf573063c8fd5ce33f171,54,54)]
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
theorem conclusion : AffineWireTree.Solves t1398 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1398

namespace W113Vega13.C08.N1402
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1402
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1402.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0x6f57efb96d721b26c99a,0x110210001110,[.raw 2 0x35f7f57 12 0x13b02013801370134022308]⟩,⟨2,0x1231f6e77bae488a3218,0x110011000211,[.raw 2 0x35f5ff5 10 0x130020131012f012c06]⟩,⟨2,0x5617c6f592ac8a8c5d4,0x1010210100100,[.raw 2 0x1df77df 8 0x138020137020104]⟩,⟨2,0x1b98ee5b29091f855332,0x1100100111200,[.raw 2 0x17df57f 12 0x12e020c040132012f012c06]⟩,⟨2,0x87026e9616819b4d5bc2,0x100100111200,[.raw 2 0x37df57f 8 0x12e02012f020604]⟩,⟨2,0xd73bb18aad969e30ef80,0x1012010000111,[.raw 2 0x1df7fd5 6 0x12f02012c02]⟩,⟨2,0x1bb9382b546fbdf5150e,0x1010010200111,[.raw 2 0x1df7fd5 11 0x192d012b012a1907012c02]⟩,⟨2,0x43aed35eaa215f0b7e72,0x110001000211,[.raw 2 0x35fdff5 26 0x13502012a02290128022614210a1f1e1a66180a140a11029815]⟩,⟨2,0xc2da7637ec279b88b60c,0x210110001110,[.raw 2 0x3dd7f57 12 0x13b02013a01370133022308]⟩,⟨2,0x3d129507c33f6a0ef5a2,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0x90d7724d0186d5e4a09a,0x121101010001,[.raw 2 0x375ddfd 21 0x1939193819371935192f192c012b01283211012d02]⟩,⟨2,0x902d5551bc54c23ed658,0x110110201100,[.raw 2 0x35d7f5f 14 0x13b013801370223080134022304]⟩,⟨2,0x2f770691d28faff9a56a,0x10112100100,[.raw 2 0x3dd77df 10 0x1380132012c06013602]⟩,⟨2,0xba17424c6f3465d09ddc,0x1000100111200,[.raw 2 0x1fdf57f 37 0x1310202f73b193902f73202ac2f05d52c102b012605ee2301aa1b0a1a141602c00e099719]⟩,⟨2,0xd45cc8fa290876754134,0x1010010201110,[.raw 2 0x1df7f57 11 0x12d02192c012b012a1907]⟩,⟨2,0x920ab7b427ab7be143ce,0x1101001021011,[.raw 2 0x177df75 33 0x136024b3b643901af387d32192e4b2c082b19270326642364220a191e1801e11b]⟩,⟨2,0x297294c6e5b65c47e8b2,0x1020010101110,[.raw 2 0x1ff7757 21 0x12d021939193819371935192f192c012b01283211]⟩,⟨2,0x2b673f9f1435b41ca15a,0x200100111100,[.raw 2 0x3fdf55f 6 0x12e02013a02]⟩,⟨2,0x9ab5cc03b8a000bdc4b8,0x2000100111100,[.raw 2 0x3fdf55f 6 0x13102013a02]⟩,⟨2,0x1a8546042d604712d298,0x1001001210011,[.raw 2 0x1f7ddf5 14 0x134022304013b01380137022308]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1402.length) := [(0xbcec652c021fe02d7ebc,3,40),(0x306a9bc858fa1ce87998,3,42),(0x658839c559d07e1474,13,43),(0x1b0d80073b740ab3b8af2,13,59),(0x2a82f7279d12ccae77262,14,45),(0x8d9bf7a7858646cd80,14,53),(0xd3eeccb9842f3bb97afc,14,54),(0x1b4018e9e108def763fd8,15,45),(0x13cd05e9e859c79452e18,15,59),(0x261b65fe65b39b81c29ee,16,45),(0x12081ed0042f7c01dc5e6,16,59),(0x2592652f6064b239eeaa,17,53),(0x157275c1414dd38d3b052,18,44),(0x34615328acf9ff472379a,18,51),(0xf8faa04f8f9ac067cf54,19,51),(0xa750029b41709a07f0bc,20,24),(0x1f36d2c34dec28daa9c30,20,50),(0x16cd12679c05664dfe31e,20,56),(0x48ae986cfb1ef8d1e0f2,21,50),(0x58bb68ac1c24fda15c4,22,40),(0x18222e897f7a57d201886,22,47),(0x1c67b2721faadc952168a,22,50),(0xa54ce7c6a48c6aecf7a2,22,56),(0x40bfd8307ac2dfc063f10,23,35),(0x49bd4938a758ef93bbb0,24,29),(0x10db8f10abcc8b91c276,24,40),(0x4a0e3f685eb1fd299e48,25,25),(0x1b537e4c53bfc935717b4,25,51),(0x2be61bc943ffa48976e4,25,52),(0x166ff9c980a59a9b9dbc,25,53),(0x3989f1230988bc99daec,26,51),(0x105bf003488d73c29f40,26,53),(0x28a8d9e9a5c87e22b8b2,27,50),(0x7d5fdf49a8942dcf64a6,28,56),(0x260182557ed46c678680,29,57),(0xe3f6d81ec267c413eaa,29,59),(0x158a049e47639748d0800,30,50),(0xfa9cfdb84d939deaca50,31,53),(0x2ab9ff27d16d6b2db867c,32,59),(0x5d13fc47344e2d55704e,35,40),(0x3959386cb61889f78ac,36,38),(0x2e83bde2ecb7484d3d9f,38,39),(0x21ec590d00fcac9ed0db,38,50),(0xa677d40d12a67ea0415,38,53),(0x61755bbbc6c97f19016f,38,55),(0x5d55162b82ccbee5c714,38,56),(0x883d9570a8ba13d37be,40,43),(0x259484e7b9487fcf2d5b,40,44),(0x1c424148dc730433987,40,46),(0x1a30a0696fd31d26d225,40,50),(0x1b547cef8b5907a2b8a0,40,53),(0x4614664bd32762f633e4,40,55),(0x20e0740d203734a81c1e,40,59),(0xbcd70ac1a1a94a69bb3,41,45),(0x15ac6b112ca5737bbb81,41,50),(0x30569f68ed9b402d7eb,42,44),(0xc0d3cb85ba1385f5f76,42,49),(0x790104abdc0f7a4a9ee0,42,53),(0x44ca032ca0055d666dbd,42,55),(0x7fef6231487a53e924,43,43),(0x1a77adcaf117d07f4467,43,45),(0x9483272ab78f883012c,43,47),(0x5bc8dcd6b7c1ca510803,43,49),(0x2995dbd4ea46972fd8bf,43,50),(0x522de7986c82042a5eb1,43,53),(0x4bdbec9699c69e5ee26,43,54),(0x2e870e3636e5983d70d0,43,57),(0x58627015b680935de88b,43,59),(0x527c45c888ae6bc7e797c,46,49),(0x85e1f62ef9c092a31b1c,46,52),(0x2e3e763c273ede069dc38,54,54),(0x225c2546861ae8f07bc0,57,59)]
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
theorem conclusion : AffineWireTree.Solves t1402 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1402

namespace W113Vega13.C08.N1403
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1403
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1403.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0xa893e007572b7c7afee,0x100100121100,[.raw 2 0x37df75f 38 0x12e027d3b01fa3901963601963403a932322f01fa2d082b0d280a195a183c1401960d05d51b]⟩,⟨2,0x1034859bfcb416fcca60,0x1000100111200,[.raw 2 0x1fdf57f 10 0x131020130012f012c06]⟩,⟨2,0x2c6f758f848ed8b036,0x1101001210001,[.raw 2 0x177ddfd 8 0x13b020b04012702]⟩,⟨2,0xa3073df435c15dcdbc8,0x121101010001,[.raw 2 0x375ddfd 21 0x1939193819371935192f192c012b01283211012d02]⟩,⟨2,0x83ae8a0c49cd00b2c20,0x110110201110,[.raw 2 0x35d7f57 8 0x127020b04013b02]⟩,⟨2,0x59addb95f2f45fababc,0x2101101010001,[.raw 2 0x375ddfd 10 0x13a0137013306012d02]⟩,⟨2,0x2506da64de408cba9da,0x1101201010001,[.raw 2 0x177ddfd 10 0x13a0137013306012702]⟩,⟨2,0x373ec8aaa6d868d6076,0x1001001210001,[.raw 2 0x1f7ddfd 8 0x13b020127020b04]⟩,⟨2,0x128189cf90528656134,0x2111011000011,[.raw 2 0x3575ff5 6 0x13a02013102]⟩,⟨2,0x36d573f69a93337ec5c,0x1211011000011,[.raw 2 0x1d75ff5 6 0x13a02012e02]⟩,⟨2,0x1acb8eb12be366c323a,0x1010012000111,[.raw 2 0x1df7fd5 8 0x132020c04012c02]⟩,⟨2,0x649564d25b2c2061246,0x2101001011011,[.raw 2 0x377dd75 6 0x13602013802]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1403.length) := [(0x11e75db13d76adabb94,3,40),(0xc8db07dc4889f0c63446,3,46),(0x19c2415f4e4c7f6964,7,40),(0x39f1fa7be4902f9592f0,7,45),(0x3fbe1414b0cf11272a6,11,53),(0x545eb7a12cfc55dd8968,13,36),(0x12877bc7d0ac375438,13,40),(0x176958abcf59506f07e,13,45),(0x4b1c227f54ddd3dbd26,14,53),(0x18411cc25d5da166c8,16,40),(0xeaf882980f96351bc4,16,43),(0xd7b2febd5386b545af2,16,46),(0x13f5ddf933b459168010,16,53),(0x779a3fef1bdc53d1a24,18,35),(0x1277896e57ca159a6524,20,50),(0xc13aa7a193f35020a4,24,29),(0x13a0f170476055a23c68,24,34),(0xb04706bd07aba34e98c,24,44),(0x2d666dcfd37c7f14a1e,24,51),(0x2f30fbd6223c42016f30,24,59),(0x10621ec7607db47c253c,25,35),(0x9b764ccaa2a56cbb606,25,53),(0x5d503bb18b4f5cd6de0,25,59),(0xd46718077f392d130e2,27,44),(0x2d3571741b1005731c5c,29,44),(0x6bde849bf3260768a20,31,53),(0x2a2d5ea90c5ad63de4a,34,38),(0x1c0c3797b85690fd4e4,34,43),(0x53547a69ffb607dd9a16,34,50),(0x16f6ff233a23f879136a,34,51),(0x5131fc25febac4d5a2a,34,56),(0xaedbbc1f139698bb8e8,34,57),(0x8d2b12588c98b57f7d0,35,36),(0x16740974e81b69af2204,35,52),(0x3961086ccddc30a621f8,35,53),(0x1852fff088f9a7e162a4,35,54),(0x18dfefbcc68efa76e752,35,59),(0x13c7799a4022add0e4a,36,38),(0x322df837015f7abc204,36,43),(0x5b115a168d080581494a,36,44),(0xa86913b695dcc8465bce,36,46),(0x4ec8a577c511e53f7a8c,36,57),(0x5c7c8e9007658977f04,38,55),(0x3162e350c952afafc5ab,39,44),(0x2dd8be774f14c9c971a6,39,50),(0x275991e573817021040a,39,56),(0x3065899b7b5c9e1cf2,40,43),(0x5fa7f5b7c49cdcce44e,40,45),(0x1059e685a44fbba7a19,40,57),(0xb9199a9f162daf2ee0,40,58),(0xd80bbfc325fe362d1b,42,50),(0x19ba7a5276caff12769,42,53),(0x6a021ecaa09e6e411,43,43),(0xf3a08216970d67b935,43,51),(0x11cb4460aab3c527781,43,54),(0x1bcc0d036f461b032aa,43,55),(0x1a04847a544c11c651f,43,57),(0x41f105f6efefcd88f4,43,58),(0x21d04374b89b34854cce,44,44),(0xcd55b9624ce2d7d7a0,44,52),(0x68302263e2105f32de1,44,55),(0x168372b70966dbd40daf,44,56),(0x18c614beb2cfb66d26e5,45,45),(0x30e5b6aed1985ca8a4ca,45,46),(0x253eec5f02c2673d31fb,45,58),(0x5877befe591912cb413b,46,49),(0x40a9e92383317d92e31a,46,53),(0x20f28a5b8ff80154b0f5,46,54),(0x189994caeb10d979a9aa,48,53),(0x8b5a78fd8ca3eb52b6d3,48,55),(0x121b5e3742e1c2be5551,50,55),(0x170ae652e3348e9b8141,50,56),(0x4e2b44458d3e93b26d69,50,59),(0x15d78d79390d0443fb69,53,53),(0x42a362b409909f3501e8,54,58),(0x254373842b6e17c7245d,55,55),(0x93de0b17196e536ca5a1,55,59),(0x72a9d1e2239856e17a7,57,57),(0x3d3fe06d0bcc37dac6e8,59,59)]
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
theorem conclusion : AffineWireTree.Solves t1403 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1403

namespace W113Vega13.C08.N1404
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1404
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1404.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x28030,0x1100100111200,[.raw 2 0x17df57f 12 0x131020b040132012f012c06]⟩,⟨2,24181,0x1101002011011,[.raw 2 0x177fd75 10 0x1360201380132012c06]⟩,⟨2,61903,0x1101102111000,[.raw 2 0x175f57f 13 0x1360131012c01250209013202]⟩,⟨2,25246,0x101101211000,[.raw 2 0x375dd7f 11 0x12c02192d012b012a1907]⟩,⟨2,10484,0x101102111000,[.raw 2 0x375f57f 10 0x12c0201380136013206]⟩,⟨2,68491,0x121101010001,[.raw 2 0x375ddfd 21 0x1939193819371935192f192c012b01283211012d02]⟩,⟨2,0x1ce71,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,51965,0x1101100111002,[.raw 2 0x175f57f 12 0x13801370136022208013202]⟩,⟨2,15196,0x100100121100,[.raw 2 0x37df75f 32 0x12e02323a4b393236323464324b2f4b2d012b0528012614190a181e0d01c81b]⟩,⟨2,0x3b9a8,0x2010110100100,[.raw 2 0x3dd77df 6 0x13802013602]⟩,⟨2,0x2a549,0x1000100111200,[.raw 2 0x1fdf57f 10 0x131020130012f012c06]⟩,⟨2,891,0x110011000211,[.raw 2 0x35f5ff5 10 0x130020131012f012c06]⟩,⟨2,41850,0x1111011000211,[.raw 2 0x1575ff5 24 0x1936022a0229032614210a1f141a0a165e0e028413013a02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1404.length) := [(3322,0,0),(6840,0,1),(6313,0,2),(6485,0,3),(6493,0,4),(6097,0,5),(6689,0,6),(6337,0,7),(6736,0,8),(5806,0,9),(6376,0,10),(6992,0,11),(5821,0,12),(3500,1,1),(7595,1,2),(5997,1,3),(5715,1,4),(5751,1,5),(6831,1,6),(5825,1,7),(6646,1,8),(5792,1,9),(6014,1,10),(7106,1,11),(5313,1,12),(0x124092,1,44),(3310,2,2),(6666,2,3),(6608,2,4),(5868,2,5),(6322,2,6),(6396,2,7),(6627,2,8),(5411,2,9),(6363,2,10),(6941,2,11),(5930,2,12),(3321,3,3),(6442,3,4),(6324,3,5),(6494,3,6),(6316,3,7),(6111,3,8),(6617,3,9),(6157,3,10),(6429,3,11),(7098,3,12),(28240,3,51),(3121,4,4),(6579,4,5),(6522,4,6),(6318,4,7),(6164,4,8),(6883,4,9),(6269,4,10),(6249,4,11),(6948,4,12),(3558,5,5),(6008,5,6),(6817,5,7),(6251,5,8),(7349,5,9),(6796,5,10),(5536,5,11),(7111,5,12),(3336,6,6),(6338,6,7),(6724,6,8),(5774,6,9),(6369,6,10),(7011,6,11),(5790,6,12),(3221,7,7),(6192,7,8),(7071,7,9),(6449,7,10),(5967,7,11),(6850,7,12),(0x2e362,7,18),(0x3bc02e,7,36),(0x6f668,7,53),(51732,7,54),(3384,8,8),(6087,8,9),(6363,8,10),(6886,8,11),(5526,8,12),(3712,9,9),(6946,9,10),(5305,9,11),(7675,9,12),(0x8f66c,9,25),(3274,10,10),(6036,10,11),(6437,10,12),(3803,11,11),(5267,11,12),(0x1c7a3,11,36),(0x5ef05,11,54),(4397,12,12),(0x151509,12,58),(0x8ce93,13,55),(0x4d5b3,15,58),(10837,16,40),(0x10b8d1,16,58),(68182,17,58),(0x436a1,18,58),(22572,20,25),(2632,20,56),(0x2895d,20,58),(0xd34b3,24,35),(28674,24,40),(0x92ddc,24,58),(82350,25,34),(0xa40e9,25,35),(0x1ee62,25,45),(75436,25,47),(0x52d94,25,51),(28513,25,53),(0xb0ff0,25,54),(19847,29,37),(96974,29,50),(0x99f96,29,56),(0xb5785,29,58),(0x52c8b,34,36),(55489,34,40),(0x1ea3d6,34,50),(0x3b96d2,35,36),(0xf3612,35,51),(0x6d1cc,35,54),(0x1b93d6,35,55),(55785,36,40),(46664,36,43),(0x85edd,36,44),(0x1e05f7,36,46),(0x1f2e43,36,57),(0xa83cc,37,50),(43836,37,55),(0x6e70a,37,57),(0x3e9c1,39,44),(712,40,40),(32141,40,51),(16929,40,55),(12253,40,56),(4450,42,50),(34025,43,44),(33171,43,55),(0x80921,44,44),(0x203244,44,55),(0x9a376,45,56),(0x4e1a4,47,58),(27623,48,55),(0x39da7,49,58),(76707,50,53),(0x16d2aa,50,55),(0x1cca3d,50,56),(0x6714c,51,55),(0xb15eb,51,58),(42417,52,56),(0xd03be,52,58),(0x1a169c,53,55),(0xa8df0,56,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(23666,![1,-1,2,1,1,-1,1,1,-3,-3,-3,4,2]),(342,![11,-40,38,-20,-33,8,13,-20,-12,33,-15,-8,5]),(48,![33,-26,-1,-1,4,-40,-3,5,32,-4,3,13,-28]),(1463,![2,4,-8,-26,-12,14,0,3,15,7,16,-8,-40]),(16011,![4,-2,-1,-4,4,-2,1,-2,-1,1,-3,-2,0]),(0x20acf,![0,0,2,-2,-4,2,2,1,2,2,-1,-3,-2]),(1296,![16,25,13,-2,-5,-26,16,-11,17,-36,-8,35,-40])]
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
theorem conclusion : AffineWireTree.Solves t1404 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1404

namespace W113Vega13.C08.N1405
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1405
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1405.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,42264,0x1101002011011,[.raw 2 0x177fd75 10 0x1360201380132012c06]⟩,⟨2,0x53f90,0x1000100111200,[.raw 2 0x1fdf57f 8 0x131020130020904]⟩,⟨2,0x22100,0x100100111200,[.raw 2 0x37df57f 30 0x12e021939323619354b347d324b2f0128042614151414140e320901fa19]⟩,⟨2,0x25863,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,21016,0x101101012001,[.raw 2 0x375ddfd 6 0x13702012d02]⟩,⟨2,0x1ce7d,0x2010110100100,[.raw 2 0x3dd77df 6 0x13802013602]⟩,⟨2,35205,0x2101001011011,[.raw 2 0x377dd75 6 0x13602013802]⟩,⟨2,0x1e710,0x1010010201110,[.raw 2 0x1df7f57 11 0x12d02192c012b012a1907]⟩,⟨2,4332,0x1010210100100,[.raw 2 0x1df77df 8 0x138020137020104]⟩,⟨2,16928,0x1101100111002,[.raw 2 0x175f57f 10 0x1370222020c06013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1405.length) := [(2961,0,0),(7022,0,1),(7109,0,2),(5357,0,3),(5246,0,4),(6814,0,5),(6976,0,6),(5966,0,7),(6198,0,8),(6835,0,9),(5547,0,10),(6366,0,11),(6089,0,12),(2871,1,1),(5693,1,2),(6393,1,3),(6606,1,4),(6188,1,5),(5526,1,6),(6920,1,7),(6660,1,8),(6415,1,9),(6287,1,10),(6034,1,11),(6041,1,12),(3743,2,2),(5244,2,3),(4836,2,4),(6267,2,5),(6695,2,6),(6051,2,7),(6501,2,8),(7424,2,9),(5060,2,10),(6487,2,11),(5768,2,12),(0x1dd46f,2,44),(3910,3,3),(8136,3,4),(5909,3,5),(5511,3,6),(6227,3,7),(6066,3,8),(5229,3,9),(7928,3,10),(5535,3,11),(6692,3,12),(0x239f43,3,46),(0x49412,3,51),(4408,4,4),(5995,4,5),(5110,4,6),(6335,4,7),(5831,4,8),(4974,4,9),(8071,4,10),(5396,4,11),(6978,4,12),(3195,5,5),(6240,5,6),(6382,5,7),(6185,5,8),(6584,5,9),(5709,5,10),(6634,5,11),(6255,5,12),(3451,6,6),(6654,6,7),(6898,6,8),(6833,6,9),(5867,6,10),(6448,6,11),(5675,6,12),(3087,7,7),(5957,7,8),(5718,7,9),(6177,7,10),(7062,7,11),(6765,7,12),(0x65939,7,51),(0x8ad4e,7,52),(77598,7,53),(3002,8,8),(5861,8,9),(5859,8,10),(7502,8,11),(6802,8,12),(3658,9,9),(4794,9,10),(6851,9,11),(6167,9,12),(0x86200,9,57),(4030,10,10),(6155,10,11),(6980,10,12),(2794,11,11),(5257,11,12),(2937,12,12),(0x2e00b,13,36),(0x2952f,13,44),(0x1dbd8,13,52),(0x8be92,13,55),(0xa1262,13,57),(0x3d095,14,36),(1924,16,43),(0x3b2c9,16,50),(0x2efd3,19,44),(0x6d1cd,20,50),(0x7e5d7,23,44),(0x42be9,24,29),(0x79d02,24,36),(14361,24,40),(0x89154,24,44),(0x10cdc3,24,45),(0x69c4d,24,51),(63841,24,53),(0x7b9e2,24,57),(0x2bb80,25,36),(25904,25,44),(0x349c0,25,51),(63160,25,52),(0x1cce1,25,53),(0x28e90,25,54),(0x2a774,25,57),(0x412ed,27,44),(20904,29,37),(0xffbf1,29,50),(44153,29,56),(0x73e21,34,51),(0x14ca46,35,36),(0x1680fb,35,57),(50906,36,43),(0xc816f,36,44),(0x3e260b,36,46),(0x76600,36,48),(0x1b452d,36,53),(22238,37,43),(0xd3744,37,50),(0x1f989,39,51),(0xc5e3a,39,56),(27387,40,46),(4331,41,44),(2249,42,50),(43310,43,44),(68866,43,51),(33922,43,55),(8225,43,57),(0x5ae26,44,51),(0x146146,44,55),(0x3d2d3,45,51),(56183,46,52),(0x66140,46,55),(0x4dc3f,46,57),(0xf0021,47,57),(0x33cc8,48,55),(52178,50,53),(0x2bcfd,50,55),(0x2634cc,50,57),(0xc46bc,53,55),(65989,53,57),(0x76ade,54,57),(10852,55,55),(0x79ef5,55,56),(0x1b48d0,55,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(606,![14,11,20,-34,-35,15,6,2,7,25,-40,12,-11]),(652,![0,1,13,8,-7,2,-15,-16,11,26,18,-40,-31]),(950,![1,4,13,8,21,3,-15,-26,-40,17,-22,-5,19]),(1855,![13,-18,30,-23,-40,-3,26,-7,2,20,-18,8,-9]),(13979,![1,-2,-1,0,-1,0,-1,2,4,1,2,-4,-4]),(470,![7,-19,-6,-3,-6,2,-14,25,38,14,18,-40,-35]),(287,![40,-39,-14,9,10,-19,-12,9,-5,-3,-5,19,8]),(391,![15,10,-40,-16,-11,28,22,24,-21,11,6,1,0])]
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
theorem conclusion : AffineWireTree.Solves t1405 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1405

namespace W113Vega13.C08.N1410
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1410
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1410.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x117b887801df5967b52,0x102101111000,[.raw 2 0x37dd57f 6 0x12c02012f02]⟩,⟨2,0xffc7188ea10a316798,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13502013002]⟩,⟨2,0xd4846561b8fe009948,0x110210000111,[.raw 2 0x35f7fd5 11 0x1938012b012a1907013502]⟩,⟨2,0x1b64c1d39914d75826,0x1001100111200,[.raw 2 0x1f5f57f 10 0x131012f012c06013002]⟩,⟨2,0x2d6634ebd4cd3d9e2e4,0x110210001110,[.raw 2 0x35f7f57 11 0x138021935012b012a1907]⟩,⟨2,0x71fc310a73c324f8b6,0x1001201111000,[.raw 2 0x1f7d57f 11 0x135021938012b012a1907]⟩,⟨2,0x222213f6a45c70902b2,0x1000100121100,[.raw 2 0x1fdf75f 37 0x131026438323702933401e13201af2c0228032601be1d141b641a3c190a1801b40d05bc1b]⟩,⟨2,0xcc460dcd47a584a500,0x1000100111200,[.raw 2 0x1fdf57f 19 0x1310205340532052c021d021b021a040e0f0f]⟩,⟨2,0x1483d2a4019057fe126,0x110012000111,[.raw 2 0x35f7fd5 6 0x13002013502]⟩,⟨2,0xaff770bdc4466622e6,0x1010010200111,[.raw 2 0x1df7fd5 11 0x192d012b012a1907012c02]⟩,⟨2,0xf3f67da9198c05057a,0x1012010000111,[.raw 2 0x1df7fd5 6 0x12f02012c02]⟩,⟨2,0x1a89bf4cb25c4c77d5c,0x100100111200,[.raw 2 0x37df57f 26 0x12e027d357d32052b04210218021704153414680e020d028915]⟩,⟨2,0x265fa93f41305808466,0x1010010201110,[.raw 2 0x1df7f57 11 0x12d02192c012b012a1907]⟩,⟨2,0xd6f0a44dd8e296d154,0x100100121100,[.raw 2 0x37df75f 30 0x12e0204f13504f1321a2b012614210a190a170a15028e1404920d0aad15]⟩,⟨2,0x7129256c03cdf74d0e,0x1010012000111,[.raw 2 0x1df7fd5 8 0x132020c04012c02]⟩,⟨2,0x1ab24d5f2c7b5394448,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1410.length) := [(0x14013107584568b56410,1,13),(0x524e25ace342dfb9384,3,13),(0x4aeda32a26583863cc4,3,14),(0x766b39d6140cac0258,3,15),(0x42b7ef0c210caec6eb8,3,17),(0x132adb09de4b4f718e,3,38),(0x1f2a178fb2d84eeb0cc,3,40),(0x3e632a966a635eebc56,13,45),(0x89affe3dc06abe2c006,13,56),(0x16ba201ff99a48fc5fc,14,14),(0x853d96829938650cc,16,43),(0x2d54279ba2da5118d2c,16,56),(0x34218ed3012f00b52a6,17,49),(0x165e89e224d2ae69484,18,18),(0xf99516b3a860b8a210,20,20),(0x1c677133536833a0610,20,25),(0xc4ab0c74c03e34a888,20,29),(0x41b962d349b63b02208,20,39),(0x290413b0ddb5f72ac5c,20,45),(0xaa44783d510bf0cf174,20,52),(0x5510310b794826fdaaa,20,53),(0x179ed250d0c9346bc4a,20,56),(0x42ce06fb49c4798210,22,43),(0x42f5806065d6ee6bc6c,23,52),(0x53c0ebf08e409b90,24,25),(0x53c0ebf08e409b90,24,29),(0x67b2bbf8d40119663ba,24,45),(0x2847e10e127ac8d69d4,24,50),(0x3d1c05e15e080c12c2,24,53),(0xf55dd1f1cef0be3e86,24,56),(0x846aee7319ff284ff0,25,43),(0x24ab9455c69269417fe,25,51),(0xeb5b6a4f9b7404b922,25,53),(0x171dfabf6dc445e9fc8,25,56),(0x388031cb2c883c3731a,26,51),(0x2bca6f7c1a7c6e697bc,26,56),(0x249821c92c8ebd1f688,27,50),(0x17a080a5ecd2a699cc,29,38),(0x398aa2375defde4dfca,29,39),(0x9483e2fdafc013d58,29,41),(0x6163761464d74698cc,29,43),(0x449f17becf86d79102c,29,45),(0x1de5e2f1af7141c9d1c,29,52),(0x10c99d3cd7722c00f742,30,56),(0x20b78ac40f89cddd82,31,43),(0x3226f45444103aaac96,33,46),(0xfab6abacf1ff9549b6,33,49),(0x29cd3217c87df950d7c,33,51),(0x17be4696c64e3957c,33,52),(0xa32c3f881161ff98a8,33,56),(0xf5f672a6725ccafd24c,39,50),(0xf29b9d60b415a7aa0c,39,53),(0x14c19522f6d014629e,40,43),(0xc39344ebe6380fa8dd,40,44),(0x9ea9cb23dc6835a148,40,50),(0x5952483b77d117cda2,40,53),(0x291a39c08f96fab2b7,41,50),(0x47c6dbd0eca06a101f,41,53),(0x11b1d7df478214a4c,42,43),(0x4316a1d06a5a857bc8,42,50),(0xefa2c8affe3e2bafaf,43,45),(0x77f555af9dc8b5afb2,43,52),(0x1f054a70bb2ceb8440b,43,56),(0x5b54dbb0d38e6cf6b5c,44,51),(0x2a8bf40301b5f59ef57,44,53),(0x15f4abc4a3d5871156f9,45,45),(0xe9f677c7d96268826cb,45,47),(0x81ce18f49924241a74,45,56),(0x11ee01ccda03998f3e33,46,49),(0x35826c2f4b13cdb85f4,46,54),(0x20b75c29f7913cc44,47,52),(0x189c2d3250057636189,50,50),(0x6ac9e62bf9d0cdd80c,50,51),(0x3026a489e6017392849,52,53),(0x2d201356548046ff78b,56,56)]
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
theorem conclusion : AffineWireTree.Solves t1410 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1410

namespace W113Vega13.C08.N1411
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1411
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1411.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,58316,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13502013002]⟩,⟨2,0x227ca,0x1000100111200,[.raw 2 0x1fdf57f 19 0x1310205340532052c021d021b021a040e0f0f]⟩,⟨2,33731,0x1001100111200,[.raw 2 0x1f5f57f 10 0x131012f012c06013002]⟩,⟨2,0x1f2d2,0x110012000111,[.raw 2 0x35f7fd5 6 0x13002013502]⟩,⟨2,0x292d2,0x1000100121100,[.raw 2 0x1fdf75f 27 0x13102053714340f320f2c05270c1d021b061a02190218100d3217]⟩,⟨2,76101,0x110110201110,[.raw 2 0x35d7f57 25 0xa34052e052c0a27021f041d021b021a021908101e15013802]⟩,⟨2,0x22535,0x10110201110,[.raw 2 0x3dd7f57 8 0x127020138020b04]⟩,⟨2,99518,0x1010010200111,[.raw 2 0x1df7fd5 11 0x192d012b012a1907012c02]⟩,⟨2,9543,0x110110201100,[.raw 2 0x35d7f5f 23 0x537143405330a24021d021b0414021214110138020104]⟩,⟨2,0x234c4,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1411.length) := [(5579,0,0),(12229,0,1),(11299,0,2),(12261,0,3),(12515,0,4),(12578,0,5),(11740,0,6),(11983,0,7),(11980,0,8),(12328,0,9),(12005,0,10),(11700,0,11),(11854,0,12),(5913,1,1),(12012,1,2),(12198,1,3),(11656,1,4),(12239,1,5),(12241,1,6),(11292,1,7),(11903,1,8),(12055,1,9),(11568,1,10),(12745,1,11),(12399,1,12),(0xb65f7,1,45),(0xdfbf0,1,54),(5652,2,2),(11961,2,3),(12838,2,4),(12233,2,5),(11621,2,6),(12580,2,7),(12083,2,8),(12443,2,9),(12280,2,10),(10869,2,11),(11467,2,12),(5903,3,3),(11992,3,4),(11754,3,5),(11795,3,6),(12210,3,7),(11814,3,8),(11543,3,9),(12072,3,10),(12055,3,11),(12097,3,12),(0x32d25,3,13),(0x43888,3,24),(0x80322,3,29),(30460,3,38),(0x428ee,3,39),(0x1be6f,3,40),(52736,3,43),(0x31e8b,3,50),(0xee88c,3,51),(0x59b5e,3,52),(47616,3,53),(0x1bc740,3,54),(0x14dab0,3,55),(5587,4,4),(11689,4,5),(12377,4,6),(11272,4,7),(11963,4,8),(11759,4,9),(11594,4,10),(12695,4,11),(12169,4,12),(5790,5,5),(11858,5,6),(12065,5,7),(11736,5,8),(11224,5,9),(11999,5,10),(12454,5,11),(12312,5,12),(5828,6,6),(12623,6,7),(11938,6,8),(11818,6,9),(12357,6,10),(11460,6,11),(11754,6,12),(5619,7,7),(12319,7,8),(12653,7,9),(11584,7,10),(12265,7,11),(11989,7,12),(6016,8,8),(11958,8,9),(12177,8,10),(11632,8,11),(11766,8,12),(5675,9,9),(12401,9,10),(11674,9,11),(11780,9,12),(5893,10,10),(12097,10,11),(11935,10,12),(6077,11,11),(12316,11,12),(6165,12,12),(0x23938,14,46),(40517,18,46),(56626,18,52),(24725,18,55),(0x319f6,20,29),(4252,20,43),(0x7b7a5,20,45),(0x5f43a,20,50),(0x23955,20,51),(0xa69a4,20,52),(0x36066,20,53),(44852,24,34),(0x3e46a,24,36),(0x9a074,24,45),(1987,24,49),(6954,25,43),(74878,29,29),(9168,29,31),(0xce8d0,29,36),(0x77d0f,29,39),(1308,29,40),(12828,29,43),(93745,29,49),(0x297a0,29,50),(0x4cf24,29,52),(0x9b195,29,54),(0x3c473,29,55),(5091,31,44),(0x3e51f,31,46),(0x38989,31,52),(81088,31,55),(0x1abd0,34,43),(0x63665,34,50),(0x74990,34,52),(0x307a9,34,53),(0x9b736,35,54),(0x1a1d53,36,44),(0x1788ee,36,50),(0x11e718,36,52),(0x2eaf4,36,55),(53413,39,47),(0x98c41,39,50),(332,40,43),(31563,43,45),(6651,43,47),(58830,43,53),(6068,43,54),(37858,44,46),(0x87295,44,51),(0xa6f6b,45,45),(0x57d94,45,47),(0xf7f99,45,54),(0x146f59,46,51),(0x9a0e4,46,52),(0x5eb94,46,53),(0xffdb3,46,54),(85090,47,52),(0x9c42b,49,53),(0x694a3,49,54),(0x6eded,50,54),(0xc79ac,52,55),(0x1201a0,55,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(494,![28,-24,40,2,-39,-12,25,-34,5,1,-19,31,10]),(255,![8,25,-26,8,7,19,-9,-15,-17,-20,-11,40,30]),(14898,![2,2,0,-2,-3,1,1,2,-4,4,-1,-1,0]),(3478,![26,14,15,-19,-5,-31,-12,24,-10,-40,14,0,1])]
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
theorem conclusion : AffineWireTree.Solves t1411 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1411

namespace W113Vega13.C08.N1414
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1414
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1414.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 29 → CachedRows.Data := ![⟨2,0x152b133df0f48617097054,0x1000210101100,[.raw 2 0x1ff775f 26 0x13902012901261421401d0a1c0a1b0a1a0a140a130a0d01d215]⟩,⟨2,0x18153c85ef448c16b361c,0x1000120101100,[.raw 2 0x1fdf75f 23 0x139021e3805340532052c01260e1d0c190218040d2813]⟩,⟨2,0xb51d85f5dc03d6ee5e3a0,0x1000110201100,[.raw 2 0x1fd7f5f 33 0x139024b371934032b0488231420321e7c1d321c281a0a191e13140e280d03b31b]⟩,⟨2,0x65a11a531c5d5be1f64fc,0x100100121100,[.raw 2 0x37df75f 30 0x12e0204f13504f1321a2b012614210a190a170a15028e1404920d0aad15]⟩,⟨2,0x467f641c5c02893580ce2,0x100100111200,[.raw 2 0x37df57f 26 0x12e027d357d32052b04210218021704153414680e020d028915]⟩,⟨2,0x3f69b84dcc9a37d0d85ae,0x1000210101110,[.raw 2 0x1ff7757 25 0x1390201040196397d357d34062b0126781d0a1c3c0e01af11]⟩,⟨2,0x645719facd0b13e839608,0x1110010001211,[.raw 2 0x15f7f75 29 0x138020c040f39193705351e3332324b2c012b061d041b0a18080e3717]⟩,⟨2,0x1f7c81d8c9423f1fa1bd4,0x110012000111,[.raw 2 0x35f7fd5 6 0x13002013502]⟩,⟨2,0x34e1c89b6962d8cef3dc,0x110020001111,[.raw 2 0x35fff55 27 0x1380214390a350a3405330532052c081d04190218020e040d0f17]⟩,⟨2,0x9dd45171be8d5b66addac,0x120010001111,[.raw 2 0x37f7f55 35 0x13802193901e13702de35193401e13301e132642d04290d280826018c1d0a0d04a619]⟩,⟨2,0x4ef19daf85add16d99df4,0x1012010000111,[.raw 2 0x1df7fd5 6 0x12f02012c02]⟩,⟨2,0x12b158e7345e1e8523caa,0x1021101110000,[.raw 2 0x1f5d5ff 35 0x193901e13702de35193401e13301e132642d04290d280826018c1d0a0d04a619013802]⟩,⟨2,0x2a848c4b7fce50f222b42,0x101102111000,[.raw 2 0x375f57f 8 0x12c020132020c04]⟩,⟨2,0x1fc11a9b190b5e876f3a6,0x1010010201110,[.raw 2 0x1df7f57 11 0x12d02192c012b012a1907]⟩,⟨2,0x2a421eeb60cbc7ab41bc,0x10011000112,[.raw 2 0x3df5fd7 27 0x132025f393738323705362d2c022b1422161d04181e12140d4617]⟩,⟨2,0x37fd423c87aaffc0ce7ba,0x110100201110,[.raw 2 0x35dff57 29 0x1380137012c022408323919371932322c032b022801261e19140e6413]⟩,⟨2,0x13d3a5f7c9df561a35c02,0x1111010021011,[.raw 2 0x1577f75 31 0x4b3955382837053628352d2c022b0e1d04140212240d321701330132012c06]⟩,⟨2,0x16e3144e174c3bac4e94c,0x1011011020011,[.raw 2 0x1d75ff5 30 0x4f13504f1321a2b012614210a190a170a15028e1404920d0aad15012e02]⟩,⟨2,0x29dde48c150c198948648,0x1001011210001,[.raw 2 0x1f75dfd 29 0x323919371932322c032b022801261e19140e641301380137012c022408]⟩,⟨2,0x4020e57fc346bfed49e94,0x1111010020011,[.raw 2 0x1577ff5 31 0x5f393738323705362d2c022b1422161d04180212300d461701320131012c06]⟩,⟨2,0x342102ba3209f75935720,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0x171d3a9b82aa41c36f0b8,0x1021101010011,[.raw 2 0x1f5ddf5 35 0x4b3701e13603db3501e132642f0c2b032a04290a2101961d1e1602ac0c03db19013402]⟩,⟨2,0x7e2e6b7de9705033773ee,0x100100211100,[.raw 2 0x37dfd5f 25 0x12e020a3905380537053505340532041d02190212020d0515]⟩,⟨2,0x3a5393fdc600a5d1b7612,0x1000200110100,[.raw 2 0x1fff5df 19 0x133020a390a380a350534061d0219020e050f]⟩,⟨2,0x1a1a7c43cdc0a50364980,0x111001210011,[.raw 2 0x357ddf5 33 0x4b371934032b0488231420321e7c1d321c281a0a191e13140e280d03b31b013902]⟩,⟨2,0x11ed7bf5a773d4d8e2bec,0x1101210011,[.raw 2 0x3f5ddf5 33 0x5539413705351e325a2c032b0a27161f261d041a1a1904160a13641b0134020c04]⟩,⟨2,0x7b3482d516c42aedec18,0x20011000111,[.raw 2 0x3ff5fd5 15 0x1320219371936192c012b0128190b]⟩,⟨2,0x254cb4a52a307c593ba78,0x20011001111,[.raw 2 0x3ff5f55 33 0x13801350132067d396437193632341933192e322c022b0228321d0a12280d6419]⟩,⟨2,0xab7ed4b357af6d40ca8c,0x1111000010211,[.raw 2 0x157fdf5 35 0x6e3801aa373c36052e0a2b2c1d16180c1236111410220e220d01e11901390132012c06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1414.length) := [(0x12bef3a45ef2a3bd518d32,3,38),(0xb5ff8bf8eb7f901ac70f6,3,40),(0x685dadf826b8c036b2ed4,13,13),(0x1ae5dfd5de38653470920,13,14),(0x1dff3e323181bd7baf32,13,43),(0x794282620b263526071e,14,43),(0x862e0c5607e76ce983430,16,16),(0x1b1e61310fdd64e7e3c66,16,43),(0x2f0d5752d541f6974e51c,17,17),(0xcaea238fa764cf0b0fe98,17,19),(0xee7dab753cf033b0c24,18,43),(0x15aebfe6ca3b6b8a3e54c,19,19),(0x786e5d0457f42ba8a8da0,19,46),(0x3ccaf86670d1c1cd45e4c,19,51),(0x28dcc2b12806e4aa0c170,20,22),(0xb2ddf39ae877365dd76c8,20,25),(0x4a4c2c82493b7f1bc402c,20,30),(0x9d6bfa5a37573a752fb88,20,39),(0x893f27e5ff85d05f9b308,20,50),(0xda1fb23c01a93ebde4612,20,52),(0xd1e970d4477d69e0c0c,21,25),(0xdd995847f4deeba995170,21,50),(0x3899885565cfdc75c2f38,22,22),(0x10ae6a2db570df595ed5d4,23,25),(0x290741f0caa56bea88f9e,23,55),(0x50ddc25ae4662a2493aa,24,43),(0xabf161cfae23ef0815cb4,24,55),(0x1c21b7ccf26238fe654d2,25,40),(0x33ed2556e9045128ec84,25,43),(0x1eb21d50f69e7091e5d122,26,45),(0x3154e689426da1324c2e,27,43),(0x97cbc5130e35d2ed679fe,27,55),(0x2e03110b01f9ee85074b50,28,29),(0x327de34f1c4028ec558a8,29,29),(0xf8452da5b8ce4a1204e44,29,30),(0x6cfe6c301a6261e08cfc0,31,52),(0x2703e3bc4ebb718e56e26,31,55),(0xb1c52f7ea6c7a4c16195a,33,46),(0x1cd1b14c54a6e29c000b0c,33,52),(0x6a430a13c4824d6a7db21,38,44),(0x2bb638508618cee5c8ff6,38,50),(0x126270e5c9c1ad70ebd6a,38,52),(0x4aea878d8917a58878cd5,38,55),(0x2150dc64b5a617fa82cbe,38,56),(0x829f7fee09563785e5b3f,38,57),(0x4f8adf35462723942958,40,43),(0x19b721a766cf482f75511,40,50),(0x5731c4c29bac0c7d5f61d,40,52),(0x24190a64f798e3142bf2d,40,53),(0x6b6f3f94ba4e49c289472,40,57),(0x177d6f48fcdf7e5b964f,41,43),(0x3931b62d502f8f1bbcd18,41,50),(0x5458f03ef5201bac5f7d5,41,55),(0x885c36c4a4d544d66e21,41,56),(0x9cda38f8c5ffef395059,41,57),(0x2194a4bf7bc34729ab59e,42,44),(0x2077bb7ff3e464f580f74,42,50),(0x3c4ad6f9cb47cf114479b,42,53),(0x494e26f895e21d8b8bc9,42,55),(0x4edd0f35850b35d20beb5,42,56),(0x1ede601e707d2fb595f71,42,57),(0x30d123b2def9e7ea07fe3,43,44),(0x57cc1bcc29c4314ebcb5,43,56)]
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
theorem conclusion : AffineWireTree.Solves t1414 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1414

namespace W113Vega13.C08.N1415
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1415
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1415.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0xbe030c7f813be91b4f4c,0x110010002111,[.raw 2 0x35f7fd5 6 0x13802013502]⟩,⟨2,0x900115ae02798fbe02ca,0x110010001112,[.raw 2 0x35f7f57 11 0x138021935012b012a1907]⟩,⟨2,0x1acfa68a4d5b82559344a,0x110012000111,[.raw 2 0x35f7fd5 6 0x13002013502]⟩,⟨2,0x7773ec4e5cd013d75472,0x120010001111,[.raw 2 0x37f7f55 37 0x1380202933703db35323402c53302ac327d2d042911280926192501b41d0a14140d05d51b]⟩,⟨2,0x39303e2b9e783d768c4e,0x1100100111200,[.raw 2 0x17df57f 10 0x131020b040132020904]⟩,⟨2,0x1406678a91b5e92cf79e,0x1001101211000,[.raw 2 0x1f5dd7f 25 0x13502323819373234192e032b032a0a1e0a1d14190a106415]⟩,⟨2,0x7c4d27adc802db50e7a0,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13502013002]⟩,⟨2,0x7376841e4f7e86e0e44,0x1001101112000,[.raw 2 0x1f5d5ff 6 0x13502013802]⟩,⟨2,0xc8d5a488d9cd72719e0a,0x1000100121100,[.raw 2 0x1fdf75f 23 0x131021e3805340532052c01260e1d0c190218040d2813]⟩,⟨2,0x2f970d35ac4d04d9fa92,0x1021101110000,[.raw 2 0x1f5d5ff 37 0x2933703db35323402c53302ac327d2d042911280926192501b41d0a14140d05d51b013802]⟩,⟨2,0x20919a23705c231a3e3fe,0x1020110101100,[.raw 2 0x1fd775f 12 0x1350134012f022408013902]⟩,⟨2,0x15ef2d27a16054aea312,0x1120110001110,[.raw 2 0x17d7f57 15 0x1360219371932192c012b0128190b]⟩,⟨2,0xf934bf5cc0db7947786c,0x100100111200,[.raw 2 0x37df57f 26 0x12e027d357d32052b04210218021704153414680e020d028915]⟩,⟨2,0x10982e65f00f263a02f48,0x1000110121100,[.raw 2 0x1fd775f 23 0x193619343231012b012632240a1f141914186413013902]⟩,⟨2,0x101810122ba2c83bb18c,0x1010010201110,[.raw 2 0x1df7f57 11 0x12d02192c012b012a1907]⟩,⟨2,0x15f568bfb19fea47326c,0x120111001110,[.raw 2 0x37d5f57 15 0x1360132012c061937012b01281907]⟩,⟨2,0xeb62684b253c311a1a1e,0x120101010011,[.raw 2 0x37dddf5 12 0x13902240401350134012f06]⟩,⟨2,0x13787a3f08804288c21b2,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1415.length) := [(0x9e898e90385904382188,3,13),(0xb715b947e0f1f330dc0e,3,40),(0x250af5f4871a5e5b23d0,7,43),(0x209d810d5d3a3eb8b7f4,13,25),(0x1829d227016f7ad3cf0b8,13,49),(0x35d656683b898443844e8,13,56),(0x181bac617795817e5778,14,25),(0x3fffe66c12d5b3ff527b4,14,56),(0x1dae0f7cdc5e2f5068f8,15,25),(0x6022f317f579e65463dc,15,52),(0x1c46aa4519e39919aac6,16,45),(0x2aa50430589ad0a0af916,16,49),(0x2145ebaa8a75a04cad09a,16,55),(0x2146af15c52d52b75f568,16,56),(0x1d83a656920ce1e796c34,17,46),(0x2cf7efed6b9bc33f7c428,17,51),(0x30dc2650ba1b97c0b726c,17,54),(0x73868520d05ac9e54b1c,18,18),(0x1ef66ce20f309e345070,20,25),(0x2d386728d755dd8a09c7e,20,52),(0x632d401c7daf1a838996,20,55),(0x10437d369dbe8707a6648,21,25),(0x1952b4312fdcd733eec74,23,25),(0x4cda5fda7d83810c8fef4,23,52),(0x1a75324b047744195117c,23,55),(0x8d6baabad2986261b80,24,25),(0x856897cabc508a89ed28,24,44),(0x4a43b57fbfe6449e8c2e8,24,45),(0x2a9091d6060c047238972,24,46),(0x26e7dda2ee87f99f11b68,24,50),(0x5cc3fd17c9df3022e408,24,51),(0xc870c1189fe5e97ae0b8,24,52),(0xe0a1c6646c18f636f0,25,38),(0x2909a965ac004d130e30,25,43),(0x1b6c10950a78b1fa04ec8,25,49),(0x17e63bb33f376c50cc4,25,54),(0x253307ec4aba1bd69054,26,54),(0x2031cbea83c44a19d364a,27,44),(0x4ea3b13ac279ca1110284,27,50),(0x11e584412a6b5e816f734,29,29),(0x269443cee7ff156c3038c,29,36),(0x3428c07b7cfc5c4febf6,29,43),(0x306aa7249913d9f4fccf6,29,44),(0x416a13424d5a0fedb23a4,30,36),(0x12a125d5d24bb98ce0d54,30,51),(0xc07aedfa2784ffb4619c,31,46),(0x1d9ce885058071acb5f10,31,52),(0x985867875ea80f28a3ca,32,54),(0x6c02f7c3263734e917476,33,44),(0x1a4ee3ff79444dec4dffa,33,52),(0x255bbce7700f23d483ba2,33,54),(0xa136b6a09aabbfa07898a,35,54),(0x61402dafb513c65d0832,36,42),(0x1c32ef229eafaf5f7a194,36,43),(0x695ba88625a7a39dd23,38,44),(0x73c5cb41cda46835407ee,39,39),(0x6b2b1b1c8173b5956d,40,43),(0x97f260215946b6aa5340,40,53),(0x7070bf39e30f508ae5e,40,55),(0x5f800f2f041226640,41,43),(0x10bd7b59fb601f577fc4,41,44),(0x151157fc24d1b88d70b0,41,50),(0x2b63c187f59daf0acd94,42,44),(0x4f12a0116fc6a6789a48,42,52),(0x16b4ff8f07a561e2fcc6,42,55),(0x24dda59117106854d15,43,43),(0x35cec4ac7f3be3ac67f5,43,44),(0x9975f1d2655171e30b38,43,52),(0x369cbdc293b03c9b0dbf,43,54),(0x623f259764cca3c92e5c,43,56),(0x300f0773d9c7d16bfb1ec,45,54),(0x5c63b829c8efc21c4cb1,46,46),(0x1bf2e5ca986b485c94153,49,52),(0x8aa92461903300730fa0f,50,54)]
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
theorem conclusion : AffineWireTree.Solves t1415 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1415

namespace W113Vega13.C08.N1417
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1417
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1417.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x41da2e804632343ef4d16,0x110012000111,[.raw 2 0x35f7fd5 6 0x13002013502]⟩,⟨2,0x2479f328361bb953a2324,0x110012001111,[.raw 2 0x35f7f55 8 0x130020304013802]⟩,⟨2,0x228f6f9aa66718c778a06,0x1001100111200,[.raw 2 0x1f5f57f 8 0x131020904013002]⟩,⟨2,0x16461c8c441c98b847354,0x101101211000,[.raw 2 0x375dd7f 11 0x12c02192d012b012a1907]⟩,⟨2,0x47a0f4057a15f9e415784,0x1020110101100,[.raw 2 0x1fd775f 14 0x1350134012f0224080139020904]⟩,⟨2,0x1e88580680125e555ff64,0x1001102110000,[.raw 2 0x1f5f5ff 8 0x138020130020304]⟩,⟨2,0x59ddf63112f4d1a61b2e,0x1000100111200,[.raw 2 0x1fdf57f 19 0x1310205340532052c021d021b021a040e0f0f]⟩,⟨2,0x10754ee5ff58b870e9ca6,0x110010201111,[.raw 2 0x35f7f55 19 0x5390a340a22041f021a021602130f0f013802]⟩,⟨2,0x3c5a8e4676f079e47ded4,0x1000100121100,[.raw 2 0x1fdf75f 23 0x131020a340532052c021f061d021a02190218060d1413]⟩,⟨2,0x54906f0a9d152d31e3f2,0x110011000211,[.raw 2 0x35f5ff5 8 0x130020131020904]⟩,⟨2,0x11ba9cb2920be43d2a398,0x1101100111200,[.raw 2 0x175f57f 32 0x413741360a344b2e2d2c022b081d041a1e1820120611180e020d01961b013202]⟩,⟨2,0x468406d92991b387125c,0x1120110001110,[.raw 2 0x17d7f57 15 0x1360219371932192c012b0128190b]⟩,⟨2,0xcd6d6d4539e5b66d7a22,0x120110101100,[.raw 2 0x37d775f 23 0xa340a24011d011b0118011401120a0f01390135012f06]⟩,⟨2,0x2e6e5bcea59224d4bf08e,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0x12ad699406c5a1bacb3e6,0x1000110121100,[.raw 2 0x1fd775f 25 0x193619343231012b012632240a1f1419141864130139020904]⟩,⟨2,0x3bde28d3fc15d3c5c3304,0x120101010011,[.raw 2 0x37dddf5 19 0x1e3901293c240a210c1d550b01350134012f06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1417.length) := [(0x263d37a66e1023fc2b81a0,3,13),(0x53f9e2eb5b29a7cc71060,3,14),(0x6ada1c3e93ccf87db9d18,3,18),(0x118d1dc7495e629fcdb4,3,24),(0x36568cee92ce4ba0e2d74,3,26),(0x217e573874809268c67e0,3,40),(0x1dec0204e1a1a7d6f4bca,7,43),(0x34cdb8ec572c716560390,11,14),(0x1f630873faf44e151b3ea,14,46),(0x2109dbcf7f52b9cee67dc,16,51),(0x33ec764cdc564214b0ede,16,52),(0xc84798c09444b7fd3f960,17,46),(0x7385ea993f2598cc0a7e8,17,54),(0x7d365952b0789fd2f988,18,18),(0x1e4f62408004a01c85100,18,25),(0xaea52dc591b2d8fc561b0,18,49),(0x50290b2cbfcfca9a9e656,18,52),(0xd4eb12beb889acbdcde4,18,55),(0x8a4b18dd8a110055cd94e,18,57),(0x1134f70d6913a5601e81c,19,52),(0xb66e3f3d9626555e5a854,20,52),(0x160afa3486e4fa37b6f0c,21,25),(0x1b986c538dc8ffc523868,22,25),(0x79bcd7fcca30b0388ca70,23,52),(0x175d5a5163abbd1c484d2,24,39),(0x31951ed9e420080678ba,24,43),(0xf836e0ec52c8ebbd27efe,24,45),(0x2415bf09097c361105f9a,24,46),(0x1cacb81c0da0342676d72,24,55),(0x12426087e588165056070,25,25),(0x1360c274def36a4ac5b20,25,31),(0x388013a6b6f29d28b6a6,25,42),(0xce45301a89314ac695d4,25,43),(0x64684f91e820a4bd9dc6,25,49),(0x1c70fa4654c09268b88fc,26,52),(0x79b501b782f09f636607c,26,54),(0x6a6751420a66776f1d616,27,50),(0x3e312af65a8e91fe90042,27,57),(0x1e2f3950fd6bf29821bf8,29,29),(0x6d46b74bb50d54fda163c,29,36),(0xe67e5c6ba14a20853232,29,43),(0x10bb53b95959254d8bbc82,29,44),(0x174cec198eca3d3e0e716,29,50),(0xa633fb4c8f84df0a34718,30,36),(0x44c0a9a1269ba80d4fca,30,44),(0x1a40c399e6d19762aab30,31,31),(0x815e83e1033a9fcf613b8,31,44),(0x8bc8884ddafbabcb2029c,31,46),(0x8372213b92881f05916e0,31,52),(0x24b77a4e6d0a4af2b8606,33,52),(0x1715492c1a8bc1380e457a,34,53),(0x15ec1bac8518a7b435832e,34,55),(0x1899a4f12fce9b2fe0c2f0,36,36),(0xee0d80d2cf3593e58d432,36,39),(0x44e48fe447aff84c260,36,41),(0x23d4cdeb90732fe7b4858,36,43),(0x123c32cdc503a228723e0e,39,39),(0x68952ff0a7bbfe84c436a,39,44),(0x3ac9ea1a5c2c07847360,40,44),(0x237722152397402e311f,40,57),(0x1645a3506b824d4a9289,41,44),(0xffc01ba7726645d3442d,42,52),(0x8fbcc628175c4a635da,43,43),(0xaa2d6ba0a46224e28713,43,44),(0x27f57033a62b0bdaeb726,43,52),(0xabe28d5a9c9d70f7b80b,43,54),(0xf082fc0785e6e648cbef9,44,56),(0x98e8f337e18305a4650cf,46,46),(0x2709314362177076bc674,46,54),(0x302000411d83748830cc6,49,54),(0x1b65d0f79ca3b490d95b42,50,54),(0xe2ea0168f451fa7fd355c,52,54),(0xbc4079650cbb0cffbdb14,54,55),(0x279c8b9fe786dea56a039c,54,57),(0x2617274ec41b052290ce,55,55),(0x14c8b0a4f8b7a4fbdd1ba1,56,56)]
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
theorem conclusion : AffineWireTree.Solves t1417 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1417

namespace W113Vega13.C08.N1419
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1419
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1419.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0xb44f4492aa59a94b2b416,0x110010201111,[.raw 2 0x35f7f55 25 0x3234012b0a230c1f021d021a0a160a13021028013715013802]⟩,⟨2,0x179c937c04b7a946911012,0x1000100111200,[.raw 2 0x1fdf57f 19 0x1310205340532052c021d021b021a040e0f0f]⟩,⟨2,0x2bc857f91c00431690645a,0x1000100121100,[.raw 2 0x1fdf75f 23 0x131020a340532052c021f061d021a02190218060d1413]⟩,⟨2,0x1a5f8c8f02623819a3faa2,0x1001102110000,[.raw 2 0x1f5f5ff 8 0x138020130020304]⟩,⟨2,0x223a2d7f149f2fbd130fc,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13502013002]⟩,⟨2,0x2c0a8c647efaab3bc938a8,0x20110101110,[.raw 2 0x3fd7757 6 0x12702013a02]⟩,⟨2,0x25e92c6e6115faac7ec3aa,0x110012000111,[.raw 2 0x35f7fd5 6 0x13002013502]⟩,⟨2,0x5e4868744edf47106a640,0x1010010200111,[.raw 2 0x1df7fd5 11 0x192d012b012a1907012c02]⟩,⟨2,0x69f1eec884f63f6cc2008,0x1010010201110,[.raw 2 0x1df7f57 11 0x12d02192c012b012a1907]⟩,⟨2,0x43826da4a83b76bee6474,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0x20319d89c82c0ba65a0ad6,0x121101010001,[.raw 2 0x375ddfd 28 0x1963a0196397d387d34062b01280a20321f781d0a1b02c515012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1419.length) := [(0x154a5e6adf028a39422264,1,13),(0x8007181bd34b12056b6a20,1,14),(0x25fd64047386a75cf870e4,3,13),(0x750e3e584ceb6096faae1c,3,14),(0x110146f882bbcb0d055a38,3,38),(0x1448178d43e59a5ea68984,3,40),(0x928fd19f62e1810d52600,3,43),(0x59154268dbb92c2132a7c,13,13),(0x7603fbf35c76f6821c38,13,43),(0x245b806c3060f9a07bc810,13,54),(0x1083c7a34d30da248b987e,14,54),(0xc0d1c753acf63e04eb288,16,25),(0x16812891f10662a49968a8,16,46),(0x5fc26be6a374dd7bb16a8,16,52),(0x80b7785355f495536afc2,16,55),(0x2be80dc518845a57da778c,17,46),(0x3592be0ae1433f627f75e,18,49),(0x5f2a0d11612e0782cdbe8,18,55),(0x1048a2aa73764251ba6b20,19,51),(0x871e944dc3f884f502c6,19,52),(0x203f2bc489feac226eb30,20,43),(0x6cff89dbf50376a3817182,20,52),(0xf9f48fcc2093f564c976c,23,52),(0x6b42f4566e4ca5a5a452,24,43),(0x2712a629a5ad60c9152b8e,24,50),(0x1042c012df1a34848df5d6,24,52),(0xb1503226fef52d83a1374,24,55),(0xb5e218728f4b2d8a4f8e8,25,25),(0x17b579a68df11ddb3942d8,25,34),(0x1f63219e2945e72d617b9e,25,39),(0x1ad3348d9e1a6c4ae08fc,25,42),(0x6b3936b244d65d4e49904,25,43),(0x6c1643d0accfd419f3268,25,51),(0x1be4353d989fc698a76b7e,25,52),(0xa0c8926dbe3a400239d74,25,55),(0xcfc1fd048df60386cb9ac,25,57),(0x30af8a5890b8e9eefce6,26,43),(0x4490dcd8ab6f3b8af90bf8,27,50),(0x16eb68a26624bbce31ed28,29,29),(0x59c642d5091b8c9145fcc,29,43),(0x5f68b2483e9f0d1f21c394,29,44),(0x422c36cca28b8aa6bc4cee,29,50),(0xed5a7ab14fa7691f8d524,30,36),(0x114ad9b3efd4521c8569e,31,43),(0x3345dabdf4fa02cf8fce38,31,46),(0x5a5ee42468621801e26ecc,31,52),(0x1148499561aacdbbdf5728,33,46),(0x8ca2430a036829ec8a7de,35,51),(0x237fa5bdb38f3f07c355c50,36,39),(0x15a33aa0e47280db79ad0,36,42),(0xd7900417e8ab6166e58,38,46),(0x5363dbc86e624c7c6ef0f6,39,39),(0x59ba933522745f00ad206e,39,44),(0x316886c4771858e543c6c,39,50),(0x35e16f383f60b5d515d45e,39,52),(0x2d79abeb28c83585334557,39,57),(0x8326424bc87c1f1fdb95,40,43),(0x8ce5704d13fd76a89e547,40,44),(0x998fac8556a3b779252c,41,50),(0x159f3eb0eaae100952df4,41,52),(0xbf2740009af00f34874c4,42,52),(0x1a5a10ed171eae05db8b,43,43),(0xe69bb3976bcad220e1441,43,52),(0x82ca77640464cccff5351,43,54),(0x6df4f854a5b4c6cb468ab,43,57),(0x11ed6ea18b09bd608f5e4f1,44,57),(0x7267c10070c907130ff46b,46,46),(0xb3ad324ac728644dacddbe,46,51),(0x544848755248ead742b4a6,46,54),(0x30ca901650779a45001759,48,54),(0x14a7258eab335b08d91447,49,49),(0x37438b84b6a64cb0dafeaa,49,58),(0x7ca7eece0c58c81584e5f8,50,54),(0x94bbb935482e2274652164,50,57),(0xc9f32fbb5ab6111f815f3,51,55),(0xfd26825c27e0a27a930d,53,53),(0x73f970a22cc8c268a2c286,54,55),(0x7e6a020f94c4f833c9e3c3,54,58),(0x31e576e1ea91b0a968fb5,55,55),(0xc50c67c355a7160d7b4383,55,57),(0x89509a11a1c58f2bec99a4,56,56)]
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
theorem conclusion : AffineWireTree.Solves t1419 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1419

namespace W113Vega13.C08.N1420
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1420
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1420.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x8f07be8147bd7f4d0d8223e,0x110210001111,[.raw 2 0x35f7f55 25 0x143a193614340f2f012b081f081d021b021608122d15013802]⟩,⟨2,0xe474486b570529545e84dce,0x1001102110000,[.raw 2 0x1f5f5ff 8 0x138020130020304]⟩,⟨2,0x46fa23c1a64f4817e8516e4,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13502013002]⟩,⟨2,0x40976eff89ea02bbc72a3ec,0x110010200111,[.raw 2 0x35f7fd5 32 0x233a143769343230042b022a121d041a0819081610131210040e01821b013502]⟩,⟨2,0x215396da6bb62e5a3b5c411e,0x1000100121100,[.raw 2 0x1fdf75f 23 0x131020a340532052c021f061d021a02190218060d1413]⟩,⟨2,0x16e551f579ff0ff86c3b5386,0x1000100111200,[.raw 2 0x1fdf57f 19 0x1310205340532052c021d021b021a040e0f0f]⟩,⟨2,0x9a6579a2f4879c0ef259188,0x101102111000,[.raw 2 0x375f57f 8 0x12c020132020c04]⟩,⟨2,0x463b99d9d07bd9c50734ffc,0x1000100110200,[.raw 2 0x1fdf5ff 23 0x1330205340532052f0a2c021f021d021a040e14030f13]⟩,⟨2,0x7d89d15977ef106eec9649c,0x101100111200,[.raw 2 0x375f57f 12 0x12f012e012c060132020c04]⟩,⟨2,0x226560e6c1952a6187873d2a,0x110012000111,[.raw 2 0x35f7fd5 6 0x13002013502]⟩,⟨2,0x86ace71582818c8cefb30d2,0x1012010000111,[.raw 2 0x1df7fd5 6 0x12f02012c02]⟩,⟨2,0x47c2d6844a6b49dcef56e2e,0x110011000211,[.raw 2 0x35f5ff5 23 0x13002143914371431012b081d081802140a1128034113]⟩,⟨2,0x208a5bceafc57c37a7cf6354,0x110201110,[.raw 2 0x3fd7f57 33 0x13a02193802c537193432300c2b05290c2801fa236e20018212640e460d04d819]⟩,⟨2,0x1817363eef437130f9c91298,0x1010010201110,[.raw 2 0x1df7f57 11 0x12d02192c012b012a1907]⟩,⟨2,0x3d08efeb1b6cefa125fb2e8,0x110101210,[.raw 2 0x3fd7777 26 0x13a0219377d357d347d31072b02260a21321d0a12780e01af15]⟩,⟨2,0xd14d7bf5dc5baa1c8b149e,0x111011000211,[.raw 2 0x3575ff5 19 0x5340532052c021d021b021a040e0f0f013102]⟩,⟨2,0x451e3b4a958523921ea3d40,0x111011020011,[.raw 2 0x3575ff5 23 0xa340532052c021f061d021a02190218060d1413013102]⟩,⟨2,0x1ad6ad1b3004edccac5a190,0x21101010011,[.raw 2 0x3f5ddf5 32 0x4f13504f1321a2b0126142104921d0a190a170a15028e140aad150134020c04]⟩,⟨2,0xd6f198f02102abf7e394c4e,0x1111001010201,[.raw 2 0x157ddfd 26 0x19377d357d347d31072b02260a21321d0a12780e01af15013a02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1420.length) := [(0x171a5b2e9f005deca717f68c,3,38),(0x10a25649ee73d7e45f9146de,3,40),(0xd539574fb4cba81a7e83ba4,13,13),(0x5e07cac88e55bcf006994a4,13,25),(0x19ca82075913c21582ad2ee,13,43),(0x44e78e997332e6ff84fe3264,13,45),(0x16a295d8bc95da8b27b8ff2c,14,14),(0x2492465bec5615fa1e81ba4,14,18),(0x1141bfe01805aaebf6cb80c,14,40),(0xf7e258e38aed060a40a692,15,43),(0x291fb2da8f08d18776d5f9b6,15,52),(0x314e4a0dd4c5ad80791b486,16,43),(0x1129af9188c357fd65266632,16,54),(0x60a56f79525d59df0058b2e,16,55),(0xfe106e9d209e31668a54e9c,17,18),(0x3bc48199714b7fa8633e89e8,17,51),(0xf05acc786ba32026de06df0,18,18),(0x15f2988e1fb766d32595b72,18,40),(0x41de28404e9176958323990,20,45),(0x407f972e46cbd1946141c4ea,20,50),(0x3d5b30282a5ec5e23ea4f316,20,52),(0x7e72afb0ffc223546a68042,20,55),(0x2b2af46316ca394efdff1414,20,58),(0x35889e0e4ee38fa2fbe72a,22,40),(0x8c4b188ab7e71efd36c7af8,22,47),(0xff198ab2dfcf7756bdb81a0,23,29),(0x2e5eff178b8c9ebcd68b95a,23,50),(0x28ffffadb56bd295fb27e5a6,23,52),(0x55d3e981a5e05aa7752d040,24,25),(0x250193e2db6c841629a25f0,24,43),(0x15e21f73083cbb18f4c078e8,24,45),(0x113230241db2900dcdf972e8,24,52),(0xb94f85bf9afb904f7561ad2,24,55),(0x1e613e729bc92759067974,25,40),(0x253cbdbf558512d58017e72,26,43),(0x18e220a54351a9b4b99e6c96,26,45),(0x22d5d8a2f36c0a94fc169fbc,26,54),(0x13422072dcc2cce4e3f2da2e,26,55),(0x143ce06c63e769413a4844be,27,50),(0x1208d52f67a29b2bd6a8ae82,28,56),(0xdd1315916cf7a4fea24d980,29,29),(0x142e52f9032a1730e974d7a8,29,31),(0x11e56a23b3e30759d5d7f058,29,32),(0xc3f22bfb2096ef088250be,29,40),(0xb497c8cc9568518c398b3c,29,42),(0x37a833e09b9e114f18f5e0,29,43),(0x15fe8ab9733e61c32159482c,29,58),(0x2f3e93254df3fa6d11bc01a2,30,54),(0x4baeff3b9a8dda2af57e650,31,31),(0x3bd8c64bbb6b417a927a710,31,43),(0x42d13e6fb174c9a66a4432da,31,50),(0x594838c8e16b5d68b22c95f8,31,52),(0x2b0c4f7b74ed7222406edb36,32,51),(0x113751e876db4dffa8c91e2,32,54),(0x3ac5bd5de911507171a0c0a0,33,52),(0x29ed6b030cbe2bfcbaf6b4e4,33,54),(0x21e933ed8ae1b5ee26a74,38,43),(0x450495e23eb0a5d2dd631d,38,52),(0x5edd152babcf56d531cc150,38,55),(0x115f4c48d8d2a5c9a0a47f2,38,58),(0x10a9cd0b2736049c3a5b5c5a,39,58),(0x87e4530d107cef25288d12,40,40),(0xaf3e7dcadd77e7ed7682a4,40,43),(0xdb83c6c4f8f25061600800f,40,44),(0xa1ae0bdaab2eb1338113fb2,40,50),(0x8100c9b9ad81a3973b633c1,40,55),(0x473663b593939b5ceee9c1,41,43),(0x3d32444fed89666c80d1119,41,47),(0x2fb6e48508ee3381fe331e4,41,50),(0xb179728fc6b0f569387bc,41,53),(0x1c38ec61e3aed7be46be809,41,55),(0x6ec9d0c9aa1fc983f7f507d,41,58),(0x7b4cb0fff17f458520f5085,42,52)]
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
theorem conclusion : AffineWireTree.Solves t1420 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1420

namespace W113Vega13.C08.N1422
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1422
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1422.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x4ca8dcd149705ea696153df0,0x1000100111200,[.raw 2 0x1fdf57f 19 0x1310205340532052c021d021b021a040e0f0f]⟩,⟨2,0x16c55a9c51f9b60f68f9e36c,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13502013002]⟩,⟨2,0xa10bce3e2f89ee3ccf6b720,0x1001101110002,[.raw 2 0x1f5d5ff 11 0x1935012b012a1907013702]⟩,⟨2,0x7f2e384d4dfe1bdf62a3214,0x1021101110000,[.raw 2 0x1f5d5ff 31 0xa365a35283437331932192f232d01281425221d040e040d0a0c551b013702]⟩,⟨2,0x3835bd67e242e03268918df8,0x110110201110,[.raw 2 0x35d7f57 32 0x1e371e341e2e1e2c01293c270a1e0c1d0c1b0a1a0219241001af190136020c04]⟩,⟨2,0x1f2e433769b5958a811e22a0,0x1000100121100,[.raw 2 0x1fdf75f 23 0x131021e3705340532052c01260e1d0c190218040d2813]⟩,⟨2,0x1ac1ff9054df6c4705bc0e90,0x1001100111200,[.raw 2 0x1f5f57f 10 0x131012f012c06013002]⟩,⟨2,0x348b1b22953dfebeef80a598,0x10110201110,[.raw 2 0x3dd7f57 10 0x127020136020c020b06]⟩,⟨2,0x108153622f3aad78cf64c55c,0x110010001211,[.raw 2 0x35f7f75 33 0x137023736643501c83364320226261d141b14191218101516144e11160e02d91b]⟩,⟨2,0x4bd5407c71217508714b190,0x1110010001211,[.raw 2 0x15f7f75 14 0x137020c0401330132012f022c08]⟩,⟨2,0x1eb2b8f1b7be7e52f9412384,0x110012000111,[.raw 2 0x35f7fd5 6 0x13002013502]⟩,⟨2,0x189da33849e13a4d985cc240,0x111011020011,[.raw 2 0x3575ff5 23 0x1e3705340532052c01260e1d0c190218040d2813013102]⟩,⟨2,0x56bb2a9935ec472fc57a510,0x1010110201100,[.raw 2 0x1dd7f5f 16 0x1350134012f0224080136020b020106]⟩,⟨2,0x2ee072d16a0c5d0aee4efd48,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1422.length) := [(0x21cdded0c9981886825dd910,3,15),(0x2972c9b92bc4b8f4385f4200,3,40),(0x36aded4e1e0ef6a00d22a970,7,20),(0xb3e62924d1852bb60b9b6f32,11,51),(0x280d1e852cd50e8f07f87e432,12,46),(0x364e57d5e3e71d2364e6eca3c,12,49),(0x3f6bca9642d922020414fcf8,13,47),(0x175177b14601d957b309d7ca,15,55),(0x31cce5be5ba826a41d971e70,16,29),(0xb113d9aa5384a478289893b8,16,45),(0x892a6058685c38fb27655018,16,49),(0x1f9feb1ddbca6a1e39177138,16,50),(0x8519ad8c160e4b2c4784a5b0,16,52),(0x36bde1d493b981f51aa033a2,16,55),(0x27605c42137b22ca1903ba0,18,43),(0xab7c25984788839940a9b75e,18,44),(0xcb5f7880ec502af21cc4730,20,24),(0x444ab76bea1e57b03b9bc00,20,25),(0x204a2975154c40ced090a930,20,29),(0x9bf393f1011601d0bdce48,20,39),(0x1739f1b132fc5116ce83779c,20,44),(0xe9bf69cdbf7b5db9c86c7978,20,50),(0x6cd7a0a872188f58687dc950,20,52),(0xbbda6def2e24de04480af0c,20,53),(0x2e24d5bbb59cdd7c408d50d8,22,44),(0x4336cd4b99a3a53dfeb316c0,23,54),(0x5a0cd709854dfd026ead4c50,24,29),(0x344bd31840c041a6c91d81e8,24,36),(0x1c40227bf01d3b96dbdb38e28,24,45),(0xd771e30f2c07e278c8e8a100,24,49),(0x9feebdda8bb0b6d6e3f88cf0,24,52),(0x985d71d5c3a79fe7da3566e,24,53),(0xf642b5323fe0675d1849ed50,24,54),(0x20bd2c73a199344845b2f0,25,40),(0x41b71aeab6f7628a4f604d0,25,52),(0x6b1720a1cbdc2f4540bf0508,29,30),(0x1f9bb88ff175880d05c620460,29,36),(0x116597bd8e16e7b94b7ea98,29,38),(0x4f536d41e5ab5615f6d8d4d0,29,39),(0x121ae86ac25075384cf912c,29,40),(0x231c6483b71f414e08a6e268,29,44),(0x36ff3593fc994e42a7febf5a,29,49),(0x56ce6f4ba56cd5c38ed469f2,29,51),(0xaaaf1dedef33beae8e7df56c,29,52),(0x224f90f34ada1a9777bf61e0,29,53),(0x2a3dbf7b775f25ac1bb8883a,30,55),(0x80a1e2ff81c4cbef0ec813f0,31,52),(0x144e3113fac7de22cc847466,31,53),(0x94b612354eedb4209ee4a0b0,32,36),(0x79b86ab1bd8e16188be85fcc,32,55),(0x2ec6d9bc6959dfd9e7ce6806,33,55),(0x653ad65ea94c5439b1923e52,34,44),(0xe060d323ce910de71600a34,36,38),(0x114943b54c981fe1f98726c4,36,43),(0xaad6f981e83612f0c0aac8ac,36,45),(0x1f9bf1473d7d66cb977141e30,36,49),(0x18a899242d95407769c22fa38,36,50),(0x228a81ce0f1bebae21bcaafc4,36,52),(0x11e308f3c66d041193d579268,36,54),(0x4fa01228041b3a107615d808,37,54),(0x298bb0aeb1399113fec01ccb,38,53),(0x144cd0bf23cd036f5b5a23c3,38,55),(0x84fbff6e48fa695d62f7f7,40,44),(0x10fb89d830e8155e9802e2f,40,53),(0x62a00536eb0ed1ea1821b5d,41,55),(0x7ebd2554471da6409834983,43,53),(0x470cf11c9c9c745510f97693,44,47),(0x282af95456397d2a28d4168ee,44,51),(0x2d84a729890767d252358b9,44,52),(0x36e0b1a77cc49d00e42f024,45,55),(0xacaee03dd97ac9cd74665eac,46,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x1e844d83b61df99c37b03dc0,![4,-4,0,0,0,-1,0,1,0,1,-1,-1,-1]),(0x62698cdf7b115f30b11d28,![28,24,-40,0,28,-40,28,-39,26,21,24,27,-39]),(0x2c5a47388c496d739bf6a790,![0,3,-4,0,2,0,-2,2,-3,2,3,-3,3]),(0x258cdf1502bb744988f0a000,![2,-2,-1,0,-2,1,4,0,-2,-1,-1,1,0]),(0x35d0e46b0a660196ff1460,![13,-19,26,0,-9,-6,-21,-40,-5,22,-7,34,25]),(0x66be89f1c27f5b784b3a78,![40,-22,-14,0,32,-10,-16,7,-11,-16,-20,-8,4])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t1422 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1422

namespace W113Vega13.C08.N1424
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1424
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1424.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,401,0x1001100111200,[.raw 2 0x1f5f57f 10 0x131012f012c06013002]⟩,⟨2,23137,0x1001102110000,[.raw 2 0x1f5f5ff 8 0x137020130020304]⟩,⟨2,0x22bac,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13502013002]⟩,⟨2,49065,0x110210001111,[.raw 2 0x35f7f55 12 0x1380134012f022408013702]⟩,⟨2,35372,0x110012001111,[.raw 2 0x35f7f55 8 0x130020304013702]⟩,⟨2,0x1f55e,0x10110201110,[.raw 2 0x3dd7f57 10 0x127020136020c020b06]⟩,⟨2,68084,0x110110201110,[.raw 2 0x35d7f57 30 0x1e383c341e2e01293c270a1e0c1d0c1b0a1a0219241001af170136020c04]⟩,⟨2,4121,0x110110201100,[.raw 2 0x35d7f5f 23 0xa340a24011d011b0118011401120a0f0136020c020106]⟩,⟨2,0x2da17,0x1000100111200,[.raw 2 0x1fdf57f 19 0x1310205340532052c021d021b021a040e0f0f]⟩,⟨2,0x1dc00,0x1000100121100,[.raw 2 0x1fdf75f 26 0x131021e3855341e3201260a1f2c1d0a1a16190c18220d018c15]⟩,⟨2,40685,0x111011020011,[.raw 2 0x3575ff5 26 0x1e3855341e3201260a1f2c1d0a1a16190c18220d018c15013102]⟩,⟨2,345,0x110010201111,[.raw 2 0x35f7f55 23 0x14380f3619341430012b021e0a1602130e102d13013702]⟩,⟨2,41576,0x1010010200111,[.raw 2 0x1df7fd5 11 0x192d012b012a1907012c02]⟩,⟨2,33855,0x1101001210001,[.raw 2 0x177ddfd 10 0x136020c020b06012702]⟩,⟨2,3374,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0x1d72f,0x101201011011,[.raw 2 0x377dd75 12 0x1380201370134012f022408]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1424.length) := [(2460,0,0),(5250,0,1),(6367,0,2),(5599,0,3),(5560,0,4),(4616,0,5),(6060,0,6),(5656,0,7),(6373,0,8),(5341,0,9),(6199,0,10),(4890,0,11),(5175,0,12),(2684,1,1),(5887,1,2),(5655,1,3),(6062,1,4),(4896,1,5),(5390,1,6),(5394,1,7),(5939,1,8),(5981,1,9),(6229,1,10),(5336,1,11),(5579,1,12),(0x13b00f,1,47),(2476,2,2),(5457,2,3),(5731,2,4),(6423,2,5),(5263,2,6),(5437,2,7),(4881,2,8),(5620,2,9),(4894,2,10),(6032,2,11),(5857,2,12),(2810,3,3),(5619,3,4),(5720,3,5),(5525,3,6),(5576,3,7),(5615,3,8),(5778,3,9),(5552,3,10),(5590,3,11),(5576,3,12),(0xe7102,3,13),(0xd5d6c,3,16),(0x179088,3,24),(0x8aa61,3,29),(0x25811,3,40),(0x2990c2,3,49),(2770,4,4),(5802,4,5),(5342,4,6),(5414,4,7),(5386,4,8),(5702,4,9),(5267,4,10),(5672,4,11),(5542,4,12),(2045,5,5),(5962,5,6),(5652,5,7),(6734,5,8),(5825,5,9),(6903,5,10),(4887,5,11),(5282,5,12),(3008,6,6),(5884,6,7),(5403,6,8),(4937,6,9),(5179,6,10),(5640,6,11),(5569,6,12),(2824,7,7),(5584,7,8),(5355,7,9),(5615,7,10),(5845,7,11),(5856,7,12),(2373,8,8),(5348,8,9),(4668,8,10),(6305,8,11),(6026,8,12),(3057,9,9),(5664,9,10),(5973,9,11),(6001,9,12),(2372,10,10),(6351,10,11),(6014,10,12),(30131,10,52),(2426,11,11),(5070,11,12),(2338,11,51),(2560,12,12),(0x2fa4b,12,24),(77429,12,43),(0xa5597,12,52),(0x15baad,12,55),(0x52d92,13,34),(7467,14,56),(72755,16,29),(0x59676,16,45),(0x457db,16,49),(2075,16,50),(0x313e0,16,56),(0x1d2eb,17,52),(2276,18,43),(69659,18,44),(0x44165,18,51),(0x2c960,18,55),(0x3a196,18,56),(29829,20,29),(0x5579f,20,50),(0x9daba,20,52),(0x1aa8e,24,29),(0xc0eeb,24,36),(0x7852f,24,45),(0x1c164,24,47),(0x58db8,24,49),(0x24949,24,52),(0x874a6,24,54),(0x2f247,25,47),(42126,29,29),(63734,29,31),(0x16cbea,29,36),(0x9dae3,29,39),(96414,29,56),(0x79cdc,31,52),(0x28353,31,56),(11761,32,52),(7262,34,43),(19705,34,50),(0xc3b33,36,49),(0x2039d6,36,50),(0x10bbc8,36,51),(0x2d1191,36,52),(0x4ec77,36,53),(0xa0130,36,54),(1685,40,43),(39349,40,52),(19267,40,54),(15549,42,56),(4552,43,47),(0x8c107,44,51),(0x3611c,46,51),(0x36895,47,50),(0xca9dd,47,55),(0x815f7,49,49),(0xaf03c,51,52),(0x38c23,51,56),(0x30f9d,52,53),(0xdfcd1,52,55),(0x242e9,53,53),(0xd49ef,54,56),(0x154b12,55,55),(22164,56,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(85129,![1,-1,4,-1,-3,0,1,-3,0,2,-2,1,-1]),(530,![26,17,-23,-1,-6,40,-10,-3,-31,-6,-33,24,14]),(762,![2,16,-4,-11,-9,17,-5,22,2,17,-11,-31,-40]),(422,![19,-24,-8,-6,-11,-3,38,15,6,-40,-11,-7,-9])]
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
theorem conclusion : AffineWireTree.Solves t1424 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1424

namespace W113Vega13.C08.N1425
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1425
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1425.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0xab3eceba38fd4f3072,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13502013002]⟩,⟨2,0x4f9d9259aea3f5f8f4,0x1001100111200,[.raw 2 0x1f5f57f 10 0x131012f012c06013002]⟩,⟨2,0x206459f03667ebe3fd6,0x1001102110000,[.raw 2 0x1f5f5ff 8 0x137020130020304]⟩,⟨2,0x2c59344801ab453934e,0x1001100110200,[.raw 2 0x1f5f5ff 12 0x137012f012e060130020304]⟩,⟨2,0x52b3efaeec128310a8e,0x1000100111200,[.raw 2 0x1fdf57f 19 0x1310205340532052c021d021b021a040e0f0f]⟩,⟨2,0x3f7bd47361e4f9d598,0x1000100120100,[.raw 2 0x1fdf7df 25 0x133020a340532052c021f061d021a02190218060d28031415]⟩,⟨2,0x2cb472052d692222fae,0x1000100121100,[.raw 2 0x1fdf75f 23 0x131020a340532052c021f061d021a02190218060d1413]⟩,⟨2,0x392d31b4478161412d6,0x110012000111,[.raw 2 0x35f7fd5 6 0x13002013502]⟩,⟨2,0x408a7c7bca10c017c24,0x110110201110,[.raw 2 0x35d7f57 27 0xa34052e052c0a27021f041d021b021a021908101e150136020c04]⟩,⟨2,0x35fbcf9cafda1a0fc6c,0x10110201110,[.raw 2 0x3dd7f57 10 0x127020136020c020b06]⟩,⟨2,0x1734101fa2f79bad6b6,0x1101001210001,[.raw 2 0x177ddfd 10 0x136020c020b06012702]⟩,⟨2,0x374490799ea779168c,0x1012010000111,[.raw 2 0x1df7fd5 6 0x12f02012c02]⟩,⟨2,0x4439e2bb233e1b72238,0x121101010011,[.raw 2 0x375ddf5 25 0x1290a21201d051c051b051a05140511050d69130138020304]⟩,⟨2,0x2b83792b95b5f810ac,0x1020010101100,[.raw 2 0x1ff775f 25 0x13802030401290a21201d051c051b051a05140511050d6913]⟩,⟨2,0xdc316ea40c81cbe812,0x1010010200111,[.raw 2 0x1df7fd5 11 0x192d012b012a1907012c02]⟩,⟨2,0x18ec9cdebbcb7c97cb6,0x111011020011,[.raw 2 0x3575ff5 23 0xa340532052c021f061d021a02190218060d1413013102]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1425.length) := [(0xe29c44739bfce1b340,1,14),(0xf2235327a6caeac8d10,1,20),(0x1330e5b7e0352afecc40,1,37),(0x208dc68321663396e4e0,1,47),(0x284e54ec2b50ff228c,3,14),(0x4dda23f5135cb31ea28,3,15),(0x1699691f006a41acde54,3,16),(0xb84fa688567293048b0,3,24),(0x12e7e44a43a9bcf019a0,3,31),(0x1fa2505437c79473d10,3,38),(0x4667e2b3c427f6125c4,3,40),(0x799a77af1eae386810,3,42),(0x83cc5b00dac30863608,7,29),(0xc27d178f565ea550e7e,11,46),(0x3e04c8b309967bf96a3a,11,49),(0x7567fce52db969c5570,12,49),(0x1ee60e362d39eb5e8f4,13,16),(0x1a55a19e162c52bef18,13,18),(0x273f2d16998773759c4,13,29),(0xb109a5cdc27ff96ac4c,13,34),(0x3c99a8f88bc25de8396,13,47),(0x29ed7003ad3102b71ea,16,45),(0x8a5e1e03e649c58552a,16,46),(0x7aa6bfda5988518e280,16,49),(0xee1408394b6d4785b1c,16,50),(0x9827501e1bdd8228f10,16,52),(0x3ac77e8212cd3838b38,17,36),(0xa70dab9e65e7060e00,18,43),(0x597f3185fdaf39d6724,18,49),(0x25835ed6af654cd65e4,18,52),(0x498c89c0299cef0feb2,18,53),(0x3711ff47e61ae8c738e,18,54),(0x3cfabe858b445ed62c8,18,55),(0x396f2f796c2ed109e3a,18,56),(0x4044b23113dc5530b8,19,56),(0x114642e8d9a422c5620,20,50),(0xbb98aae9150f217d504,20,52),(0x2410cdb6c6e0d10b608,23,54),(0x591d251a015af28b364,24,29),(0x42fbbda24384c88b4c8,24,45),(0xdeece5ba5e562352762,24,49),(0x19558a1ff38eb828e1c,24,52),(0xc1d726432271aecb94,24,53),(0x16eb54bcf860265ba47c,24,54),(0xdae7ede7a73e9142c1a,24,56),(0x3862d74fe3885e4bab4,25,47),(0x4004bff62b5e094e204,27,52),(0x487557fe8c02ba8bb0c,29,29),(0x29117dfbddf93a4297c,29,31),(0x2defe4731972af3ceb54,29,36),(0xa36676ae23fcdd0f0b4,29,39),(0x9b6738010e82197246c,29,44),(0xe37c13d8cd5b7c0c426,29,52),(0x4c48f818a1359da7c5a,29,53),(0x32d71287a404841aa10,29,56),(0x84a047a8b16be0b2d96,31,46),(0x53779c097d0099bfe50,31,50),(0xbec1a24e740a685930,32,36),(0x7e066ce96d1ba6c4c34,33,36),(0x44dab86b1c138421fba,36,45),(0x1a6006cb160983429ee4,36,49),(0xb005242d04fc066274c,36,50),(0x74b63a61aec8a746a7a4,36,52),(0x178d26de245798d1d540,36,54),(0x4e6803d6ff9d3f6ec0ea,36,56),(0x8089646227b8aa617,37,43),(0xbd8bda997981d652e97,44,46),(0x15604a4da18c3858bd49,44,51),(0x13cf47116daa83bb6670,47,50),(0x1e3088a629462a1f87c9,47,52)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x1eaf1523feb7faa20,![2,40,-37,0,36,15,-26,32,-15,4,-2,-30,-10]),(0x480fa523ef4c0b368,![13,3,-18,0,40,-12,-19,27,-22,-32,-7,19,23]),(0x3a0b3ed8685de1a1000,![1,-1,-2,0,0,0,1,4,0,-1,1,-4,-2]),(0x175ff2382fe7259607c,![3,-4,0,0,0,-1,3,-2,2,-3,-2,1,-1]),(0x590657ea415588d64a0,![1,-1,-1,0,-3,2,3,1,-4,0,0,3,-1])]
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
theorem conclusion : AffineWireTree.Solves t1425 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1425

namespace W113Vega13.C08.N1427
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1427
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1427.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x67111,0x110010000211,[.raw 2 0x35f7ff5 10 0x1350201310209020606]⟩,⟨2,0x48eb5,0x1010010201110,[.raw 2 0x1df7f57 11 0x12d02192c012b012a1907]⟩,⟨2,67218,0x100100111200,[.raw 2 0x37df57f 8 0x12e02012f020604]⟩,⟨2,12006,0x210010000111,[.raw 2 0x3df7fd5 8 0x13502012c020c04]⟩,⟨2,10812,0x201101111000,[.raw 2 0x3f5d57f 8 0x12c020135020c04]⟩,⟨2,0x2469e,0x1000100121100,[.raw 2 0x1fdf75f 23 0x131020a340532052c021f061d021a02190218060d1413]⟩,⟨2,3754,0x111011020011,[.raw 2 0x3575ff5 23 0xa340532052c021f061d021a02190218060d1413013102]⟩,⟨2,36221,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1427.length) := [(15916,0,0),(30836,0,1),(29943,0,2),(30987,0,3),(31623,0,4),(30925,0,5),(31056,0,6),(31099,0,7),(30772,0,8),(31006,0,9),(30531,0,10),(30851,0,11),(31217,0,12),(15719,1,1),(30575,1,2),(31075,1,3),(30913,1,4),(31031,1,5),(31332,1,6),(31283,1,7),(30988,1,8),(31292,1,9),(30555,1,10),(30673,1,11),(0x528f59,1,12),(7167,1,40),(16493,2,2),(31046,2,3),(29542,2,4),(31160,2,5),(30157,2,6),(30868,2,7),(30867,2,8),(30131,2,9),(31590,2,10),(30526,2,11),(31486,2,12),(15425,3,3),(30982,3,4),(30867,3,5),(30895,3,6),(30870,3,7),(30873,3,8),(30909,3,9),(30855,3,10),(30847,3,11),(30872,3,12),(0xb199b,3,13),(72211,3,25),(0x4f4fe,3,29),(0x1afe55,3,37),(45396,3,38),(66449,3,40),(13762,3,41),(0x7fa14,3,45),(0x869e6,3,50),(0x7d292,3,51),(0x3d2ac5,3,52),(0x150555,3,54),(15940,4,4),(30848,4,5),(31559,4,6),(31042,4,7),(31044,4,8),(31396,4,9),(30384,4,10),(31016,4,11),(30948,4,12),(15447,5,5),(30873,5,6),(30906,5,7),(30862,5,8),(30832,5,9),(30942,5,10),(30844,5,11),(30996,5,12),(15733,6,6),(30967,6,7),(31046,6,8),(31412,6,9),(30571,6,10),(30779,6,11),(30763,6,12),(0x7b3d5,6,54),(15460,7,7),(30764,7,8),(30920,7,9),(30730,7,10),(30770,7,11),(31128,7,12),(15515,8,8),(31107,8,9),(31016,8,10),(31072,8,11),(30612,8,12),(15708,9,9),(30692,9,10),(31146,9,11),(30624,9,12),(0xb06ba,9,45),(15697,10,10),(31398,10,11),(30486,10,12),(15814,11,11),(29918,11,12),(15885,12,12),(0x2ae7e3,12,44),(0x8b481,12,51),(0x14fb5c,12,53),(0x161e80,12,54),(0x286f8,13,20),(6768,13,45),(0x5daba,13,49),(0x28f08,16,50),(0x3d5a6,18,54),(6058,20,25),(6471,20,43),(66544,20,52),(0x5aedb,20,54),(0x807d2,22,54),(0x490dd,24,36),(0x80b96,24,44),(0xbcf51,24,45),(36942,25,25),(0x6d1da,25,29),(0x3ea0f,25,36),(21606,25,40),(3485,25,43),(0x35c06,25,45),(0x3000d,25,47),(0x5c71d,25,49),(0x8521f,25,50),(0x28a0a,25,54),(33726,26,45),(4343,29,40),(2812,29,47),(0xd83a8,29,52),(0x1a379f,29,54),(0x107824,34,50),(73783,36,47),(0x81b9d,36,50),(0xec2e2,36,52),(0xf50dc,36,53),(0x2d81a,37,44),(616,38,49),(887,40,43),(3896,40,44),(42581,40,50),(21807,40,54),(22093,43,45),(8355,43,47),(0x1d1552,44,49),(0x282c7,44,50),(0x1887c,44,51),(0x7b164,44,52),(0x1378bb,45,45),(0x8f7f4,45,47),(0xb27c3,45,50),(0x61de1,45,52),(0x88a6d,45,54),(0xae888,49,51),(0x52219,49,52),(0x32a39e,49,54),(0x68c16,50,52),(0x268c3d,50,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(23878,![4,-3,-3,0,-2,2,-4,3,2,1,1,-2,-4]),(605,![27,-1,6,0,-16,1,-5,4,-4,-10,-40,40,9]),(0x35055,![4,1,-2,0,2,-4,1,-2,0,-1,2,1,-2]),(2844,![40,-9,-13,0,-5,1,-32,6,-17,-16,-2,23,-4]),(5639,![0,4,0,0,0,0,1,-4,-2,-1,2,3,3]),(1113,![5,-35,2,0,-1,2,-8,40,20,12,-16,-27,-27]),(1221,![16,18,-40,0,26,-3,20,5,1,19,-20,0,-3]),(966,![17,11,14,0,5,3,-5,9,-13,-13,-21,-39,40])]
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
theorem conclusion : AffineWireTree.Solves t1427 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1427

namespace W113Vega13.C08.N1429
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1429
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1429.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x630f69fc8b658edffa69eaa,0x1201101111000,[.raw 2 0x1f5d57f 8 0x12c020c04013502]⟩,⟨2,0x110b05d143566045d0cc73b2,0x10110201110,[.raw 2 0x3dd7f57 8 0x127020136020b04]⟩,⟨2,0x28450bd7b034c31a1e19538,0x1001100111200,[.raw 2 0x1f5f57f 10 0x131012f012c06013002]⟩,⟨2,0x3b9c356903b24695302e81e,0x1001101111200,[.raw 2 0x1f5d57f 23 0x53605320531021d0218021404110a060a030f13013502]⟩,⟨2,0x1eeeabb2cbd359d2734b5fa,0x210010000111,[.raw 2 0x3df7fd5 8 0x13502012c020c04]⟩,⟨2,0xcd050350ccc9df6cdc6e6fa,0x110010000112,[.raw 2 0x35f7fd7 21 0x135020a360531021f021d0217021402120a030f11]⟩,⟨2,0x5585f3f120e4d961f1827e2,0x110110200110,[.raw 2 0x35d7fd7 27 0x14350a330a2c05270525021e021d02190214021014150136020304]⟩,⟨2,0xa47d7bc5f82c8fefcc2164,0x110110201110,[.raw 2 0x35d7f57 26 0x143519342d2c012b2d270a1e0a1d0a1b0a1a2610018c15013602]⟩,⟨2,0x15164a8cecad0971a208ade,0x110110000112,[.raw 2 0x35d7fd7 21 0xa350a24011d011b0118011401120a0f0136020304]⟩,⟨2,0x1a2b1f3f44ae06e9aa22322,0x1001101110002,[.raw 2 0x1f5d5ff 23 0xf3605330a24021d021b02170214021214110135020304]⟩,⟨2,0x29347a5ec05d1e96962ddf8,0x1001101111002,[.raw 2 0x1f5d57f 21 0xa360531021f021d0217021402120a030f11013502]⟩,⟨2,0x117254b55a7494bac7b040e6,0x1000100111200,[.raw 2 0x1fdf57f 19 0x1310205340532052c021d021b021a040e0f0f]⟩,⟨2,0xac039167c616a7fd07eadb2,0x1000100121100,[.raw 2 0x1fdf75f 23 0x131020a340532052c021f061d021a02190218060d1413]⟩,⟨2,0xd3506af0863d075092aaa78,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0xa6782770a0faa6059e71164,0x111011020011,[.raw 2 0x3575ff5 23 0xa340532052c021f061d021a02190218060d1413013102]⟩,⟨2,0x15feacb100e549963a20d24,0x1111011020011,[.raw 2 0x1575ff5 22 0x12902260a210a1f0a1a0a160a13420d01a511013702]⟩,⟨2,0x174d3bc7508754717708d64,0x100111200,[.raw 2 0x3fdf57f 24 0x13702012a02260a210a1f0a1a0a160a13380e0a0d01a513]⟩,⟨2,0x3311ae950b3ebcc9c0fe9ca,0x1010010201110,[.raw 2 0x1df7f57 11 0x12d02192c012b012a1907]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1429.length) := [(0x1f76e0466a403f4f5eec490c,3,15),(0x1e3767827dcd9bda4ee3cb60,3,30),(0xad3ec66e6ab9e7371017b82,3,38),(0x90321f34e56c6e7c6334272,3,39),(0xc69b6f657d62aaf030ac3cc,3,40),(0xa1c8c7a81807bc9ac0b8738,3,43),(0x39131e017141d9e935de242c,3,52),(0xd32d88256bf38848c5ee8dc,11,51),(0x853fb681b15248be64fe2a06,12,55),(0x381bb94a41f474eda46a4c,13,20),(0x417dea9a46394b4f9ebb60,13,25),(0x3ea398495e137d369231a26,13,29),(0x17b1f79dcb2bc4b8bdb5ff28,13,34),(0x778032b98571045b38f99f8,13,36),(0xcceb567233d586e5ef668,13,40),(0x42732cd0b01de688013c,13,43),(0x22937e023f8268e1609834e,13,47),(0x8d6383b50ffe45fc7a725c,14,16),(0x39c46b56c9a0beec5ad2be52,16,45),(0x166e67ca5621bd4d6351150c,16,50),(0x2fb8c0146e18d97c14a5926,16,52),(0x2c8ffe3670972f28658ee92c,16,55),(0x634d5fd3cbce418f7bcbdc,18,25),(0x108801749ae5dfaede7686c,18,43),(0x33c80e9f2bc12041825c4ce6,18,44),(0x595407523a8f76242de7520,18,54),(0x1480301e44c531987e3b486,20,20),(0x4ecc52f8a9246387459e2dc,20,31),(0x3ad712a3e197a6116d1233e,20,37),(0x1662170d35e3da343fa89e46,20,44),(0x2181a1be9596b0ac4f8c6cf8,20,50),(0x1fd42ebf3b8fa0f5c4c2fde6,20,52),(0x86fa0fc9cb7fef9cd88dc38,22,44),(0x9031ed7a20dc675c9302016,24,29),(0x667672b2b9988a43a311aa92,24,45),(0xa1d09c86a91b31de97b64c,24,52),(0x494265af68a820dc32871c76,24,54),(0x40ed4b5951830c16d5f059ac,24,55),(0x7bcd645328840cc861f3a,25,25),(0x171fa9ebb6ad4179192f2a2,25,40),(0x16ad4c56d0ca2aaf4f718d8,25,47),(0x1bc26943ff701dd84e467a6e,29,30),(0x9dbcb53ad41dc6f6ff7a5b8,29,31),(0x654dd64502cdc3e4856fbaf4,29,36),(0xa6f3ac030681c7f8149508,29,38),(0x206f670ee8555c32f3f420d9,29,39),(0xecc6d0f85e1ff495064c6a,29,40),(0x295765f3c6875bf2c49849,29,43),(0x962b4147d366de5e88f5dd5,29,45),(0x3995c35cb1680dbfb68dc02,29,50),(0x18025b14dde9486e1144f16,29,52),(0x208d20084c8f80273b543479,29,55),(0x1d2a88db33e132bb015c691c,31,45),(0x84447fe4796d2d5028e4d54,31,55),(0x1a912a6b4d2d07fd546915a8,32,36),(0x4505a17d9085947e08459e4,36,38),(0x88635b4ae9f76c15775ddce,36,43),(0xfcc2d193f2005e19407cdb14,36,52),(0x53772e70de22711a08d21312,36,55),(0x575a7e24e4881823fa9019e,37,45),(0xc9b14ddd86ed9a45c03d74b,37,54),(0x30eea23d7f87f03259ebf0,40,44),(0x559b7dc9ec46367e2b34cb,43,53),(0x99554cdac3982252c084858,44,47),(0x5d47017f1ec5c51840ba488,44,49),(0x78c83e41e98dcd4ab231f21f,44,51),(0x1da9d75805d859f7d67f3e4,44,54),(0x42fca85d0e05afc48fbfeaf3,45,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x10d80424f38da89eda8d1cd8,![0,2,0,0,1,0,-2,-3,-1,-1,0,2,4]),(0x1b4e38e239cc6b43b1ce4aba,![1,-4,2,0,-1,0,1,-2,2,-2,-2,4,-1]),(0xe66e9b7ed07e9d408dbd4,![30,-28,-40,0,24,6,-28,11,-9,-1,9,-11,13]),(0x119ebf1235ed8a720e799a,![40,2,0,0,-8,11,28,-5,-21,-6,-37,-18,-20]),(0x23fd4e5ca03dc27739a3a94,![2,4,0,0,-1,-3,0,2,-1,-4,3,-1,1])]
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
theorem conclusion : AffineWireTree.Solves t1429 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1429

namespace W113Vega13.C08.N1430
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1430
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1430.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x16793a8,0x1201101111000,[.raw 2 0x1f5d57f 8 0x12c020c04013502]⟩,⟨2,0xc2647,0x1201101110000,[.raw 2 0x1f5d5ff 12 0x1370133012c060135020304]⟩,⟨2,0xa6ffb0c,0x10110201110,[.raw 2 0x3dd7f57 8 0x127020136020b04]⟩,⟨2,0x339cf58,0x110010000211,[.raw 2 0x35f7ff5 23 0x13502053605320531021d0218021404110a060a030f13]⟩,⟨2,0xbed15af,0x110010000112,[.raw 2 0x35f7fd7 21 0x135020a360531021f021d0217021402120a030f11]⟩,⟨2,0x18801e3,0x210010000111,[.raw 2 0x3df7fd5 8 0x13502012c020c04]⟩,⟨2,0x2a2684,0x110110201110,[.raw 2 0x35d7f57 26 0x143519342d2c012b2d270a1e0a1d0a1b0a1a2610018c15013602]⟩,⟨2,0x319f0ec,0x1000100110200,[.raw 2 0x1fdf5ff 23 0x1330205340532052f0a2c021f021d021a040e14030f13]⟩,⟨2,0x1ea2dca,0x2111011000011,[.raw 2 0x3575ff5 6 0x13702013102]⟩,⟨2,0xe6657,0x111011020011,[.raw 2 0x3575ff5 23 0xa340532052c021f061d021a02190218060d1413013102]⟩,⟨2,0xf73c34b,0x1000100121100,[.raw 2 0x1fdf75f 23 0x131020a340532052c021f061d021a02190218060d1413]⟩,⟨2,0x6fd5ae4,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0x23fdd27,0x1101001210001,[.raw 2 0x177ddfd 8 0x136020b04012702]⟩,⟨2,0x11a8736,0x1010010201110,[.raw 2 0x1df7f57 11 0x12d02192c012b012a1907]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1430.length) := [(0xd0a53,0,0),(0x1a17d4,0,1),(0x1a11d7,0,2),(0x1a1252,0,3),(0x1a10e7,0,4),(0x1a0f48,0,5),(0x1a138d,0,6),(0x1a1332,0,7),(0x1a0ff4,0,8),(0x1a127a,0,9),(0x1a155e,0,10),(0x1a1557,0,11),(0x1a10b9,0,12),(0xd0a0f,1,1),(0x1a0fa1,1,2),(0x1a1203,1,3),(0x1a1485,1,4),(0x1a1042,1,5),(0x1a13f9,1,6),(0x1a140d,1,7),(0x1a1095,1,8),(0x1a11aa,1,9),(0x1a1340,1,10),(0x1a12ff,1,11),(0x1a115a,1,12),(0xa38c835,1,29),(0x12de1b61,1,45),(0x1cc9a2db,1,52),(0xd0695,2,2),(0x1a1206,2,3),(0x1a18fe,2,4),(0x1a15db,2,5),(0x1a0cd0,2,6),(0x1a15de,2,7),(0x1a1375,2,8),(0x1a133f,2,9),(0x1a154a,2,10),(0x1a0bfc,2,11),(0x1a1038,2,12),(0xd098b,3,3),(0x1a1263,3,4),(0x1a1319,3,5),(0x1a1313,3,6),(0x1a1304,3,7),(0x1a1317,3,8),(0x1a130d,3,9),(0x1a1326,3,10),(0x1a1329,3,11),(0x1a1314,3,12),(0x1d5f104c,3,15),(0x2b30167,3,20),(0x36c8cf5c,3,24),(0x3594478c,3,29),(0x4d5353b4,3,39),(0x40fe943,3,40),(0xe17965,3,43),(0xae1f6b9b,3,45),(0xc9d615da,3,51),(0x15899a3c,3,52),(0xd07fa,4,4),(0x1a1245,4,5),(0x1a13f0,4,6),(0x1a0fc7,4,7),(0x1a12dd,4,8),(0x1a1199,4,9),(0x1a0f15,4,10),(0x1a13a0,4,11),(0x1a1486,4,12),(0xd0ab8,5,5),(0x1a127b,5,6),(0x1a10d5,5,7),(0x1a14c6,5,8),(0x1a125e,5,9),(0x1a0fcd,5,10),(0x1a118b,5,11),(0x1a1643,5,12),(0xd0919,6,6),(0x1a1697,6,7),(0x1a11ff,6,8),(0x1a1403,6,9),(0x1a16b3,6,10),(0x1a1182,6,11),(0x1a1012,6,12),(0xd0849,7,7),(0x1a1264,7,8),(0x1a1244,7,9),(0x1a11ae,7,10),(0x1a15ed,7,11),(0x1a145e,7,12),(0x25160e6d,7,29),(0xd0a37,8,8),(0x1a1347,8,9),(0x1a126b,8,10),(0x1a1123,8,11),(0x1a1347,8,12),(0xd09ee,9,9),(0x1a12b0,9,10),(0x1a1409,9,11),(0x1a11b3,9,12),(0x8d37e795,9,36),(0xd087d,10,10),(0x1a17d3,10,11),(0x1a11e9,10,12),(0xd0a1b,11,11),(0x1a0fcc,11,12),(0xd0b58,12,12),(0x8b59b63a,12,44),(0xdfc0cf2,12,52),(0x136317d,13,20),(0xa97169,13,29),(0x1c9920ff,13,36),(0x3a5267a,13,39),(0x15244164,13,54),(0x41221b2,16,29),(0x2345691,16,44),(0xcf047ee,16,45),(0x29ec72ad,16,50),(0x29ad0321,18,44),(0x5643a70,19,52),(0x64b130c,20,45),(0x574c35a,20,50),(0x117ac957,20,52),(0x10c218d,22,44),(0x7e5dcfa,24,29),(0x374f9520,24,45),(0x876d503,24,49),(0x858d397,24,50),(0x5bd2df1,24,52),(0xedcdf73,24,54),(0x1308d18,28,44),(0x397bc98,29,30),(0x500f60bc,29,36),(0x1b7412bd,29,39),(0x14fd301,29,44),(0x1dc3930,29,45),(0x2c6f721,29,53),(0x15aa2207,31,52),(0x158eee03,36,44),(0xd7ac7425,36,49),(0x32486414,36,50),(0x105cbaa,36,51),(0x662f84ac,36,52),(0x4922bcee,36,54),(0x44435,40,43),(0x2da061,40,44),(0x1a5918,43,44),(0x38c7dec,43,55),(0x5d58d381,44,51),(0x12807493,44,52),(0x26053201,44,53),(0x34ca6b78,45,53),(0x35694893,45,55),(0x56c4d0bc,49,53),(0x8f1e9560,51,53),(0xc7445e,52,55),(0x128b5a6,53,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x99386d,![0,0,4,0,-2,-2,3,-3,0,0,-2,3,2]),(0x88a9e,![3,1,40,0,-22,-15,26,-34,-1,-5,-16,31,19]),(0xb90b12,![1,-2,0,0,3,0,0,-2,1,2,-4,-4,4]),(0x14605b,![1,-2,1,0,-1,-1,-1,-2,-1,-1,0,4,2]),(0x1882b6,![13,-18,8,0,-8,-6,-9,-22,-6,-6,-3,40,24]),(0x176dcf,![40,-31,-12,0,0,3,13,17,-4,-4,-30,-7,-15]),(0x74e43,![20,34,-33,0,7,-3,10,17,-22,-22,4,-3,40]),(0x6c6fe,![40,-19,-30,0,18,18,-26,-3,-33,-17,-23,24,31]),(0xd2ae6,![1,-1,3,0,-2,-1,2,-1,1,-1,-4,2,0]),(0x6442c,![10,-7,35,0,-20,-7,15,-10,7,-5,-40,24,0]),(0x21cf04f,![0,4,2,0,-1,-1,-3,-1,0,-2,1,1,2]),(0x434bfa,![40,23,-22,0,-14,-38,25,8,-20,9,26,38,-33])]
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
theorem conclusion : AffineWireTree.Solves t1430 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1430

namespace W113Vega13.C08
open QuadraticCertificate FlatCases
theorem solve1430 : AffineWireTree.Solves t1430 goal := N1430.conclusion
theorem solve1429 : AffineWireTree.Solves t1429 goal := N1429.conclusion
theorem solve1428 : AffineWireTree.Solves t1428 goal := AffineWireTree.combine t1428 l1428 goal solve1429 solve1430
theorem solve1427 : AffineWireTree.Solves t1427 goal := N1427.conclusion
theorem solve1426 : AffineWireTree.Solves t1426 goal := AffineWireTree.combine t1426 l1426 goal solve1427 solve1428
theorem solve1425 : AffineWireTree.Solves t1425 goal := N1425.conclusion
theorem solve1424 : AffineWireTree.Solves t1424 goal := N1424.conclusion
theorem solve1423 : AffineWireTree.Solves t1423 goal := AffineWireTree.combine t1423 l1423 goal solve1424 solve1425
theorem solve1422 : AffineWireTree.Solves t1422 goal := N1422.conclusion
theorem solve1421 : AffineWireTree.Solves t1421 goal := AffineWireTree.combine t1421 l1421 goal solve1422 solve1423
theorem solve1420 : AffineWireTree.Solves t1420 goal := N1420.conclusion
theorem solve1419 : AffineWireTree.Solves t1419 goal := N1419.conclusion
theorem solve1418 : AffineWireTree.Solves t1418 goal := AffineWireTree.combine t1418 l1418 goal solve1419 solve1420
theorem solve1417 : AffineWireTree.Solves t1417 goal := N1417.conclusion
theorem solve1416 : AffineWireTree.Solves t1416 goal := AffineWireTree.combine t1416 l1416 goal solve1417 solve1418
theorem solve1415 : AffineWireTree.Solves t1415 goal := N1415.conclusion
theorem solve1414 : AffineWireTree.Solves t1414 goal := N1414.conclusion
theorem solve1413 : AffineWireTree.Solves t1413 goal := AffineWireTree.combine t1413 l1413 goal solve1414 solve1415
theorem solve1412 : AffineWireTree.Solves t1412 goal := AffineWireTree.combine t1412 l1412 goal solve1413 solve1416
theorem solve1411 : AffineWireTree.Solves t1411 goal := N1411.conclusion
theorem solve1410 : AffineWireTree.Solves t1410 goal := N1410.conclusion
theorem solve1409 : AffineWireTree.Solves t1409 goal := AffineWireTree.combine t1409 l1409 goal solve1410 solve1411
theorem solve1408 : AffineWireTree.Solves t1408 goal := AffineWireTree.combine t1408 l1408 goal solve1409 solve1412
theorem solve1407 : AffineWireTree.Solves t1407 goal := AffineWireTree.combine t1407 l1407 goal solve1408 solve1421
theorem solve1406 : AffineWireTree.Solves t1406 goal := AffineWireTree.combine t1406 l1406 goal solve1407 solve1426
theorem solve1405 : AffineWireTree.Solves t1405 goal := N1405.conclusion
theorem solve1404 : AffineWireTree.Solves t1404 goal := N1404.conclusion
theorem solve1403 : AffineWireTree.Solves t1403 goal := N1403.conclusion
theorem solve1402 : AffineWireTree.Solves t1402 goal := N1402.conclusion
theorem solve1401 : AffineWireTree.Solves t1401 goal := AffineWireTree.combine t1401 l1401 goal solve1402 solve1403
theorem solve1400 : AffineWireTree.Solves t1400 goal := AffineWireTree.combine t1400 l1400 goal solve1401 solve1404
theorem solve1399 : AffineWireTree.Solves t1399 goal := AffineWireTree.combine t1399 l1399 goal solve1400 solve1405
theorem solve1398 : AffineWireTree.Solves t1398 goal := N1398.conclusion
theorem solve1397 : AffineWireTree.Solves t1397 goal := N1397.conclusion
theorem solve1396 : AffineWireTree.Solves t1396 goal := AffineWireTree.combine t1396 l1396 goal solve1397 solve1398
theorem solve1395 : AffineWireTree.Solves t1395 goal := AffineWireTree.combine t1395 l1395 goal solve1396 solve1399
theorem solve1394 : AffineWireTree.Solves t1394 goal := N1394.conclusion
theorem solve1393 : AffineWireTree.Solves t1393 goal := N1393.conclusion
theorem solve1392 : AffineWireTree.Solves t1392 goal := N1392.conclusion
theorem solve1391 : AffineWireTree.Solves t1391 goal := AffineWireTree.combine t1391 l1391 goal solve1392 solve1393
theorem solve1390 : AffineWireTree.Solves t1390 goal := AffineWireTree.combine t1390 l1390 goal solve1391 solve1394
theorem solve1389 : AffineWireTree.Solves t1389 goal := AffineWireTree.combine t1389 l1389 goal solve1390 solve1395
theorem solve1388 : AffineWireTree.Solves t1388 goal := N1388.conclusion
theorem solve1387 : AffineWireTree.Solves t1387 goal := N1387.conclusion
theorem solve1386 : AffineWireTree.Solves t1386 goal := N1386.conclusion
theorem solve1385 : AffineWireTree.Solves t1385 goal := AffineWireTree.combine t1385 l1385 goal solve1386 solve1387
theorem solve1384 : AffineWireTree.Solves t1384 goal := AffineWireTree.combine t1384 l1384 goal solve1385 solve1388
theorem solve1383 : AffineWireTree.Solves t1383 goal := AffineWireTree.combine t1383 l1383 goal solve1384 solve1389
theorem solve1382 : AffineWireTree.Solves t1382 goal := N1382.conclusion
theorem solve1381 : AffineWireTree.Solves t1381 goal := N1381.conclusion
theorem solve1380 : AffineWireTree.Solves t1380 goal := AffineWireTree.combine t1380 l1380 goal solve1381 solve1382
theorem solve1379 : AffineWireTree.Solves t1379 goal := N1379.conclusion
theorem solve1378 : AffineWireTree.Solves t1378 goal := N1378.conclusion
theorem solve1377 : AffineWireTree.Solves t1377 goal := AffineWireTree.combine t1377 l1377 goal solve1378 solve1379
theorem solve1376 : AffineWireTree.Solves t1376 goal := N1376.conclusion
theorem solve1375 : AffineWireTree.Solves t1375 goal := AffineWireTree.combine t1375 l1375 goal solve1376 solve1377
theorem solve1374 : AffineWireTree.Solves t1374 goal := N1374.conclusion
theorem solve1373 : AffineWireTree.Solves t1373 goal := AffineWireTree.combine t1373 l1373 goal solve1374 solve1375
theorem solve1372 : AffineWireTree.Solves t1372 goal := N1372.conclusion
theorem solve1371 : AffineWireTree.Solves t1371 goal := AffineWireTree.combine t1371 l1371 goal solve1372 solve1373
theorem solve1370 : AffineWireTree.Solves t1370 goal := AffineWireTree.combine t1370 l1370 goal solve1371 solve1380
theorem solve1369 : AffineWireTree.Solves t1369 goal := N1369.conclusion
theorem solve1368 : AffineWireTree.Solves t1368 goal := N1368.conclusion
theorem solve1367 : AffineWireTree.Solves t1367 goal := N1367.conclusion
theorem solve1366 : AffineWireTree.Solves t1366 goal := N1366.conclusion
theorem solve1365 : AffineWireTree.Solves t1365 goal := AffineWireTree.combine t1365 l1365 goal solve1366 solve1367
theorem solve1364 : AffineWireTree.Solves t1364 goal := N1364.conclusion
theorem solve1363 : AffineWireTree.Solves t1363 goal := AffineWireTree.combine t1363 l1363 goal solve1364 solve1365
theorem solve1362 : AffineWireTree.Solves t1362 goal := N1362.conclusion
theorem solve1361 : AffineWireTree.Solves t1361 goal := N1361.conclusion
theorem solve1360 : AffineWireTree.Solves t1360 goal := AffineWireTree.combine t1360 l1360 goal solve1361 solve1362
theorem solve1359 : AffineWireTree.Solves t1359 goal := AffineWireTree.combine t1359 l1359 goal solve1360 solve1363
theorem solve1358 : AffineWireTree.Solves t1358 goal := AffineWireTree.combine t1358 l1358 goal solve1359 solve1368
theorem solve1357 : AffineWireTree.Solves t1357 goal := AffineWireTree.combine t1357 l1357 goal solve1358 solve1369
theorem solve1356 : AffineWireTree.Solves t1356 goal := N1356.conclusion
theorem solve1355 : AffineWireTree.Solves t1355 goal := N1355.conclusion
theorem solve1354 : AffineWireTree.Solves t1354 goal := AffineWireTree.combine t1354 l1354 goal solve1355 solve1356
theorem solve1353 : AffineWireTree.Solves t1353 goal := N1353.conclusion
theorem solve1352 : AffineWireTree.Solves t1352 goal := N1352.conclusion
theorem solve1351 : AffineWireTree.Solves t1351 goal := N1351.conclusion
theorem solve1350 : AffineWireTree.Solves t1350 goal := N1350.conclusion
theorem solve1349 : AffineWireTree.Solves t1349 goal := AffineWireTree.combine t1349 l1349 goal solve1350 solve1351
theorem solve1348 : AffineWireTree.Solves t1348 goal := AffineWireTree.combine t1348 l1348 goal solve1349 solve1352
theorem solve1347 : AffineWireTree.Solves t1347 goal := AffineWireTree.combine t1347 l1347 goal solve1348 solve1353
theorem solve1346 : AffineWireTree.Solves t1346 goal := AffineWireTree.combine t1346 l1346 goal solve1347 solve1354
theorem solve1345 : AffineWireTree.Solves t1345 goal := AffineWireTree.combine t1345 l1345 goal solve1346 solve1357
theorem solve1344 : AffineWireTree.Solves t1344 goal := AffineWireTree.combine t1344 l1344 goal solve1345 solve1370
theorem solve1343 : AffineWireTree.Solves t1343 goal := N1343.conclusion
theorem solve1342 : AffineWireTree.Solves t1342 goal := AffineWireTree.combine t1342 l1342 goal solve1343 solve1344
theorem solve1341 : AffineWireTree.Solves t1341 goal := N1341.conclusion
theorem solve1340 : AffineWireTree.Solves t1340 goal := N1340.conclusion
theorem solve1339 : AffineWireTree.Solves t1339 goal := N1339.conclusion
theorem solve1338 : AffineWireTree.Solves t1338 goal := N1338.conclusion
theorem solve1337 : AffineWireTree.Solves t1337 goal := N1337.conclusion
theorem solve1336 : AffineWireTree.Solves t1336 goal := AffineWireTree.combine t1336 l1336 goal solve1337 solve1338
theorem solve1335 : AffineWireTree.Solves t1335 goal := AffineWireTree.combine t1335 l1335 goal solve1336 solve1339
theorem solve1334 : AffineWireTree.Solves t1334 goal := AffineWireTree.combine t1334 l1334 goal solve1335 solve1340
theorem solve1333 : AffineWireTree.Solves t1333 goal := N1333.conclusion
theorem solve1332 : AffineWireTree.Solves t1332 goal := AffineWireTree.combine t1332 l1332 goal solve1333 solve1334
theorem solve1331 : AffineWireTree.Solves t1331 goal := AffineWireTree.combine t1331 l1331 goal solve1332 solve1341
theorem solve1330 : AffineWireTree.Solves t1330 goal := AffineWireTree.combine t1330 l1330 goal solve1331 solve1342
theorem solve1329 : AffineWireTree.Solves t1329 goal := AffineWireTree.combine t1329 l1329 goal solve1330 solve1383
theorem solve1328 : AffineWireTree.Solves t1328 goal := AffineWireTree.combine t1328 l1328 goal solve1329 solve1406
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

theorem solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
    have v1214 : Valid t1214 x := by
      refine push_valid 38 t1213 ⟨l1213, false⟩ x v1213 ?_
      change 0 ≤ evalLinear l1213 x
      rw [e1213]
      exact hpos 2364 (by decide)
    have e1214 : evalLinear l1214 x = signedMass w 5767 := eval_mask w 5767 l1214 (by decide +kernel)
    have v1215 : Valid t1215 x := by
      refine push_valid 38 t1214 ⟨l1214, false⟩ x v1214 ?_
      change 0 ≤ evalLinear l1214 x
      rw [e1214]
      exact hpos 5767 (by decide)
    have e1215 : evalLinear l1215 x = signedMass w 3271 := eval_mask w 3271 l1215 (by decide +kernel)
    have v1216 : Valid t1216 x := by
      refine push_valid 38 t1215 ⟨l1215, false⟩ x v1215 ?_
      change 0 ≤ evalLinear l1215 x
      rw [e1215]
      exact hpos 3271 (by decide)
    have e1216 : evalLinear l1216 x = signedMass w 4412 := eval_mask w 4412 l1216 (by decide +kernel)
    have v1217 : Valid t1217 x := by
      refine push_valid 38 t1216 ⟨l1216, false⟩ x v1216 ?_
      change 0 ≤ evalLinear l1216 x
      rw [e1216]
      exact hpos 4412 (by decide)
    have e1217 : evalLinear l1217 x = signedMass w 6968 := eval_mask w 6968 l1217 (by decide +kernel)
    have v1327 : Valid t1327 x := by
      refine push_valid 38 t1217 ⟨negLinear l1217, true⟩ x v1217 ?_
      change 0 < evalLinear (negLinear l1217) x
      rw [evalLinear_neg, e1217]
      exact neg_pos.mpr (hneg 6968 (by decide))
    have e1327 : evalLinear l1327 x = signedMass w 4404 := eval_mask w 4404 l1327 (by decide +kernel)
    have v1328 : Valid t1328 x := by
      refine push_valid 38 t1327 ⟨l1327, false⟩ x v1327 ?_
      change 0 ≤ evalLinear l1327 x
      rw [e1327]
      exact hpos 4404 (by decide)
    exact solve1328 x (fun j => hw.nonneg _) (weights_mass w hw) v1328
  obtain ⟨s, h0, hm, he⟩ := hs
  refine ⟨s, h0, hm, ?_⟩
  rw [quadratic_eq_classical] at he
  exact he
end W113Vega13.PhysicalCase

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1.H2 := W113Vega13.PhysicalCase.solution
