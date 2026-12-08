import OMAReductions.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H3_R1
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
def t2 := AffineClosure.positive t1 l1
def l2 : Linear 13 := ![1,-1,1,1,-1,-1,-1,1,1,-1,1,1,-1]
def t3 := AffineClosure.positive t2 l2
def l3 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,1,-1,-1]
def t4 := AffineClosure.positive t3 l3
def l4 : Linear 13 := ![-1,-1,1,-1,1,1,-1,-1,1,-1,-1,-1,1]
def t1082 := AffineClosure.negative t4 l4
def l1082 : Linear 13 := ![1,1,-1,-1,1,-1,1,1,-1,1,-1,-1,1]
def t1083 := AffineClosure.positive t1082 l1082
def l1083 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,1]
def t1084 := AffineClosure.positive t1083 l1083
def l1084 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,-1]
def t1085 := AffineClosure.positive t1084 l1084
def l1085 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,1,-1,-1]
def t1086 := AffineClosure.positive t1085 l1085
def l1086 : Linear 13 := ![-1,1,1,-1,1,-1,-1,-1,1,-1,-1,1,1]
def t1087 := AffineClosure.positive t1086 l1086
def l1087 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,-1,1]
def t1088 := AffineClosure.positive t1087 l1087
def l1088 : Linear 13 := ![-1,-1,-1,1,1,-1,1,-1,1,1,1,1,-1]
def t1089 := AffineClosure.positive t1088 l1088
def t1090 := AffineClosure.negative t1088 l1088
def l1090 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,-1,1,1,1,-1]
def t1091 := AffineClosure.positive t1090 l1090
def l1091 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t1092 := AffineClosure.positive t1091 l1091
def t1093 := AffineClosure.negative t1091 l1091
def t1094 := AffineClosure.negative t1090 l1090
def l1094 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,-1,-1,1]
def t1095 := AffineClosure.positive t1094 l1094
def t1096 := AffineClosure.negative t1094 l1094
def t1097 := AffineClosure.negative t1087 l1087
def l1097 : Linear 13 := ![-1,1,1,1,-1,-1,1,-1,1,-1,1,1,-1]
def t1098 := AffineClosure.positive t1097 l1097
def t1099 := AffineClosure.negative t1097 l1097
def t1100 := AffineClosure.negative t1086 l1086
def l1100 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,-1,1]
def t1101 := AffineClosure.positive t1100 l1100
def l1101 : Linear 13 := ![-1,-1,1,-1,1,-1,1,-1,1,-1,1,1,-1]
def t1102 := AffineClosure.positive t1101 l1101
def l1102 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,1,1,-1]
def t1103 := AffineClosure.positive t1102 l1102
def l1103 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,-1]
def t1104 := AffineClosure.positive t1103 l1103
def t1105 := AffineClosure.negative t1103 l1103
def l1105 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,-1,1]
def t1106 := AffineClosure.positive t1105 l1105
def t1107 := AffineClosure.negative t1105 l1105
def t1108 := AffineClosure.negative t1102 l1102
def t1109 := AffineClosure.negative t1101 l1101
def t1110 := AffineClosure.negative t1100 l1100
def l1110 : Linear 13 := ![-1,-1,1,1,-1,-1,-1,1,1,-1,1,1,-1]
def t1111 := AffineClosure.positive t1110 l1110
def l1111 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,-1,-1,1]
def t1112 := AffineClosure.positive t1111 l1111
def t1113 := AffineClosure.negative t1111 l1111
def t1114 := AffineClosure.negative t1110 l1110
def l1114 : Linear 13 := ![1,-1,1,-1,-1,-1,1,-1,1,-1,1,1,-1]
def t1115 := AffineClosure.positive t1114 l1114
def l1115 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,-1,-1,1]
def t1116 := AffineClosure.positive t1115 l1115
def t1117 := AffineClosure.negative t1115 l1115
def t1118 := AffineClosure.negative t1114 l1114
def t1119 := AffineClosure.negative t1085 l1085
def l1119 : Linear 13 := ![-1,1,1,1,-1,1,-1,1,-1,1,-1,-1,1]
def t1120 := AffineClosure.positive t1119 l1119
def l1120 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,-1,1]
def t1121 := AffineClosure.positive t1120 l1120
def l1121 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t1122 := AffineClosure.positive t1121 l1121
def t1123 := AffineClosure.negative t1121 l1121
def l1123 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,1,-1,1,1,-1]
def t1124 := AffineClosure.positive t1123 l1123
def t1125 := AffineClosure.negative t1123 l1123
def t1126 := AffineClosure.negative t1120 l1120
def l1126 : Linear 13 := ![1,1,1,-1,-1,-1,1,-1,-1,-1,1,1,-1]
def t1127 := AffineClosure.positive t1126 l1126
def t1128 := AffineClosure.negative t1126 l1126
def l1128 : Linear 13 := ![1,-1,1,1,1,-1,-1,-1,1,-1,-1,1,-1]
def t1129 := AffineClosure.positive t1128 l1128
def l1129 : Linear 13 := ![-1,1,1,1,-1,-1,1,-1,1,-1,1,1,-1]
def t1130 := AffineClosure.positive t1129 l1129
def t1131 := AffineClosure.negative t1129 l1129
def l1131 : Linear 13 := ![-1,1,1,-1,-1,1,-1,1,-1,1,-1,-1,1]
def t1132 := AffineClosure.positive t1131 l1131
def t1133 := AffineClosure.negative t1131 l1131
def t1134 := AffineClosure.negative t1128 l1128
def t1135 := AffineClosure.negative t1119 l1119
def l1135 : Linear 13 := ![-1,1,1,1,-1,-1,1,-1,1,-1,1,1,-1]
def t1136 := AffineClosure.positive t1135 l1135
def l1136 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,-1,1]
def t1137 := AffineClosure.positive t1136 l1136
def l1137 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,1,-1,1,1,-1]
def t1138 := AffineClosure.positive t1137 l1137
def t1139 := AffineClosure.negative t1137 l1137
def t1140 := AffineClosure.negative t1136 l1136
def l1140 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,1,-1,1,1,-1]
def t1141 := AffineClosure.positive t1140 l1140
def t1142 := AffineClosure.negative t1140 l1140
def t1143 := AffineClosure.negative t1135 l1135
def l1143 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t1144 := AffineClosure.positive t1143 l1143
def t1145 := AffineClosure.negative t1143 l1143
def l1145 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,1,-1,1,1,-1]
def t1146 := AffineClosure.positive t1145 l1145
def t1147 := AffineClosure.negative t1145 l1145
def l1147 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,-1,1,1,-1]
def t1148 := AffineClosure.positive t1147 l1147
def t1149 := AffineClosure.negative t1147 l1147
end W113Vega13.C00

namespace W113Vega13.C00.N1089
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1089
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1089.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x60d9a69,0x110010000211,[.raw 2 0x35f7ff5 10 0x13202012c0209020606]⟩,⟨2,0x7c2dacf,0x210010000111,[.raw 2 0x3df7fd5 30 0x132027d364b341930192f4b2c322b02280727012664232819501202c519]⟩,⟨2,0x4fd0e27,0x2010010000111,[.raw 2 0x3df7fd5 30 0x135027d364b341930192f4b2c322b02280727012664232819501202c519]⟩,⟨2,0x16079ad,0x1020010000111,[.raw 2 0x1ff7fd5 26 0x135026436192e192b0229032732230a201e1c0a1a0a1901af15]⟩,⟨2,0x3c826b3,0x1201101111000,[.raw 2 0x1f5d57f 30 0x7d364b341930192f4b2c322b02280727012664232819501202c519013202]⟩,⟨2,0x4752188,0x1000100121100,[.raw 2 0x1fdf75f 19 0x12c020532052f0220021d02190218020d0a0f]⟩,⟨2,0xd218f8,0x100100121100,[.raw 2 0x37df75f 26 0x12b02373637353230192e01280a2116190a150a14140d018215]⟩,⟨2,0x25943dc,0x101101111200,[.raw 2 0x375d57f 10 0x12b0209020606013502]⟩,⟨2,0x1bfa5ea,0x2101101111000,[.raw 2 0x375d57f 30 0x7d364b341930192f4b2c322b02280727012664232819501202c519013502]⟩,⟨2,0xdce997,0x121101111000,[.raw 2 0x375d57f 26 0x6436192e192b0229032732230a201e1c0a1a0a1901af15013502]⟩,⟨2,0x84805da,0x110101021100,[.raw 2 0x35ddf5f 14 0x1360135012b0206080130022204]⟩,⟨2,0x14a9007,0x10110201100,[.raw 2 0x3dd7f5f 19 0x133020a34052f1423021d0219021504120f0f]⟩,⟨2,0x69a5407,0x20110101100,[.raw 2 0x3fd775f 32 0x133024636553523341e3001270196230421141d021904161812040e040d5f1b]⟩,⟨2,0x1bee806,0x10120101100,[.raw 2 0x3ddf75f 31 0x1330219364b344b3201af30322f4b2b03280227322314191412140e01c819]⟩,⟨2,0x77bc676,0x1001010120011,[.raw 2 0x1f777f5 14 0x13002220401360135012b020608]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1089.length) := [(0x91a7d,0,0),(0x123469,0,1),(0x12388d,0,2),(0x123725,0,3),(0x12369f,0,4),(0x123546,0,5),(0x123858,0,6),(0x123540,0,7),(0x123556,0,8),(0x12372b,0,9),(0x1239f0,0,10),(0x123810,0,11),(0x1237ea,0,12),(0x813eaddb,0,36),(0x5b72c953,0,51),(0x155335bc,0,52),(0x161fbd2e,0,54),(0x919cc,1,1),(0x1238b4,1,2),(0x1236d2,1,3),(0x1236e4,1,4),(0x1234d9,1,5),(0x1238d3,1,6),(0x1234bf,1,7),(0x1234b4,1,8),(0x123723,1,9),(0x123a65,1,10),(0x12381d,1,11),(0x123873,1,12),(0x196e800d,1,47),(0x91b06,2,2),(0x1236c8,2,3),(0x123775,2,4),(0x123818,2,5),(0x123616,2,6),(0x1237ec,2,7),(0x123856,2,8),(0x1236d4,2,9),(0x123528,2,10),(0x123658,2,11),(0x123646,2,12),(0x4fbb0c6,2,39),(0x6ad9dce7,2,54),(0x91b88,3,3),(0x12372f,3,4),(0x12371c,3,5),(0x123712,3,6),(0x123722,3,7),(0x123706,3,8),(0x123700,3,9),(0x1236e6,3,10),(0x12370a,3,11),(0x123736,3,12),(0x1ca84a156,3,34),(0x5598188,3,40),(0x177d075b,3,45),(0x429bdc37,3,47),(0x8c5dcfa,3,52),(0x9a9660e1,3,53),(0x91b52,4,4),(0x1236d9,4,5),(0x123728,4,6),(0x1236cf,4,7),(0x1236ea,4,8),(0x123729,4,9),(0x123796,4,10),(0x123748,4,11),(0x123711,4,12),(0x91aee,5,5),(0x12382c,5,6),(0x1235d8,5,7),(0x123585,5,8),(0x12374a,5,9),(0x123901,5,10),(0x123797,5,11),(0x123837,5,12),(0x91b10,6,6),(0x123845,6,7),(0x12383f,6,8),(0x123703,6,9),(0x123528,6,10),(0x12366a,6,11),(0x123646,6,12),(0x9fa51e1,6,29),(0x1e073a6,6,39),(0x23c1ae8a,6,52),(0x2d9cb861,6,54),(0x91ae9,7,7),(0x123596,7,8),(0x123734,7,9),(0x123917,7,10),(0x1237cb,7,11),(0x123814,7,12),(0x91a9e,8,8),(0x1236fb,8,9),(0x12392e,8,10),(0x1237b0,8,11),(0x1237f2,8,12),(0x91b8f,9,9),(0x1236b9,9,10),(0x1236d5,9,11),(0x12371e,9,12),(0x19701b78,9,25),(0x45eeba8,9,39),(0x4e57c563,9,52),(0x6e63a98b,9,54),(0x919c4,10,10),(0x1235d8,10,11),(0x123593,10,12),(0x91b4f,11,11),(0x12367f,11,12),(0x91b47,12,12),(0x44e783b,13,53),(0xc6e4062,15,44),(0x5e2ee9,16,53),(0x11813e43,17,44),(0x14a8176,18,25),(0x13d756,18,29),(0x84547f5,18,44),(0x82d84e9,20,44),(0x25a6e19,20,47),(0x2d3fce,21,39),(0x177ba080,21,51),(0x4f14bea,22,47),(0x231e7e6,22,51),(0x1b0c7248,22,52),(0x14a8628a,23,47),(0x5286833,24,25),(0x33108adf,24,35),(0xac0dfee,24,44),(0x6bead25,25,25),(0x6af8ff,25,39),(0x827f4de,25,48),(0xba4bfca,26,47),(0x8214f97,27,51),(0x12f24928,27,54),(0x15839cd7,29,35),(0x68c032,29,39),(0xfb1b2c,29,40),(0x4d093f6,29,45),(0x6968603,31,34),(0x1ede4ec3,31,52),(0x802e55a,31,53),(0xa7d600b,31,54),(0x1432e3c7,33,54),(0x2a5301cb,34,44),(0x5af3ced5,34,48),(0x3d8f85d,35,39),(0x7e11bc86,35,45),(0x11c26b4a,36,50),(0x22e5d4,39,43),(0x14295b2,39,44),(0x146b239,40,47),(0x202c4c7d,44,52),(0x42bd4b44,44,54),(0x26a800e5,45,53),(0x1426e3b,46,51),(0xe12a09f,47,47),(0xbfd4c5,47,48),(0x298c1e0b,47,53),(0x2994def4,48,53),(0x8a02bff,49,51),(0x1c2fe7d,49,52),(0x4425e842,51,51),(0x12d13a3c,53,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0xcf206,![30,40,-20,0,3,25,-21,25,28,-2,-39,-13,-17]),(0x965f85,![4,-4,-2,0,0,0,1,0,1,-4,0,1,0])]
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
theorem conclusion : AffineWireTree.Solves t1089 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1089

namespace W113Vega13.C00.N1092
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1092
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1092.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x32b0fefc5ab2f9ec6eb4,0x1010010000211,[.raw 2 0x1df7ff5 10 0x13502012b0209020606]⟩,⟨2,0x41bd85e0e050839f479a,0x110010001120,[.raw 2 0x35f7f5f 28 0x1380237365f2c032708213c1d1e1910170816081502130e12018717]⟩,⟨2,0x1129ae19b6e19c7af300,0x1011011000211,[.raw 2 0x1d75ff5 8 0x131020604012b02]⟩,⟨2,0xdf5ceee3ea603668c,0x1010011000211,[.raw 2 0x1df5ff5 10 0x135020604012b020904]⟩,⟨2,0x29392cdbd6052d01953c,0x1000100211100,[.raw 2 0x1fdfd5f 25 0x12c0232381933322f192b042a01286423141d0a1c1e197d15]⟩,⟨2,0x288d63b62192dd834788,0x100100121100,[.raw 2 0x37df75f 33 0x12b024b35019630192f322e192c02280227012632230a201e1d0a160a0d01961b]⟩,⟨2,0x160f5d452c2d2c1de0c8,0x10210101100,[.raw 2 0x3df775f 23 0x1330205362d3414312d300127081f141d06131c126e13]⟩,⟨2,0x642c6c2237d4973329e,0x111011200011,[.raw 2 0x3575ff5 25 0x32381933322f192b042a01286423141d0a1c1e197d15012c02]⟩,⟨2,0x71263569492a759ef60,0x10120101100,[.raw 2 0x3ddf75f 27 0x13302283814342830142b0128021d061b10190e120a0e040d4b17]⟩,⟨2,0x78026301996cc33928,0x1101201010011,[.raw 2 0x177ddf5 23 0x5362d3414312d300127081f141d06131c126e13013302]⟩,⟨2,0x55d70dbeeff132afaac,0x1101021010011,[.raw 2 0x177ddf5 27 0x283814342830142b0128021d061b10190e120a0e040d4b17013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1092.length) := [(0x217d6e98c7d57ccade8c,3,38),(0x13504f6568a3c3e552c6,3,41),(0x3c6ce33dc3a639ad83fc,6,39),(0x776c16239a8683086f8,6,42),(0x3d3b6dd5bfa94d81cffa,9,39),(0x5f2a5b123a1e49172f8,13,25),(0x38dd3d8553254bd42e4c,13,47),(0x1517a950f602638ac230,13,54),(0x4894c3890f37e1bf2b90,14,18),(0x1547748669a5184d0124,15,47),(0x1d4c3efd2f45e54100c8,18,52),(0x129c89963d5082579458,20,25),(0x2d09498aa555122ebc9e,20,43),(0x2c27a1a2e91e2099a48e,20,47),(0x5b97a2a4f0602df754a,20,50),(0x1b1562973114a4cf1048,20,55),(0x1d774f9c3c3baf9fc4f8,21,25),(0x17c28896f8988d7f1cd8,21,29),(0x15e274598ac89c7a174,21,31),(0x11abdb11a27ed32e0cea,21,51),(0x314c961071f2b1951d90,21,54),(0x104429793e8422854784,21,56),(0xae9ed52e767e23dd018,22,23),(0x157bf964dcf5a15612c,22,25),(0x867b07383e96bdd0524,22,26),(0x13211f7887dac8290b5c,22,31),(0x43782bb5e69220b8864e,22,45),(0x1ba61c710663e81a40ae,22,54),(0x36254e2f216b3677bbb8,22,56),(0x1199b599dbdaa209e950,23,25),(0x160a69935e426086e502,23,46),(0x51f7aa4e40a2d35a3e50,23,51),(0xf503002c4125d2b2c74,23,55),(0x17ee7cb311cf5a5e2ed4,25,26),(0x1a0f32aae089cdc7b738,25,27),(0x1829726d03884b43b2e,25,40),(0x259cd29c9527898eac4,25,41),(0x1a32f78c43e247718688,26,29),(0x3ff42a31b1786890903a,26,44),(0x3aed38ca506983a378a8,26,53),(0x23018d04c01a8855f5f0,27,29),(0x1df21498b19046603fa,27,39),(0x36582c97d1aed2eb8926,27,46),(0x3a743b84370f5d8deca0,27,51),(0x2cfa08653c08de92e7a0,27,53),(0x105c3f43e3a259d0fb32,28,44),(0x44efc209dd24ec0ef4d6,28,48),(0x1a7c42d47dcf64123158,29,32),(0xbce4b0262b0c972fcdc,29,33),(0x96b26e8ed7b463308c,29,38),(0x469ec4e5f2728ad99a2,29,40),(0x59cf9f94de219581ec4,29,41),(0x782b5ebe8515743dd96,29,42),(0x496749fdc9026e265e58,30,46),(0x1b03dfcc626a1bdde002,30,48),(0x57c07a81665542ceed68,31,53),(0x75f99f6ef70ecd18ad98,33,43),(0xa799d9f785d8dba57a6a,33,47),(0x2b1549dd9e4c699f85b0,33,54),(0x1388daab9d860f493978,33,56),(0xcaab9b69f3d1ef7522,35,39),(0x2008aeded1eb94b524a,38,44),(0x4a159737ebfaade1c18,38,51),(0x10c19cf309490afd4db4,39,43),(0xc6ea6e596773ba7fc65,39,50),(0x9f0c43ceb864d3ba2b2,39,54),(0x1e903bc15f6771139eb,39,55),(0x467c66a8229449873e9,40,46),(0xcf7296db3e9fe6452a3,40,47),(0x580b57625bcbcfac940,40,51),(0xc1b70015849c8a57794,40,54),(0x284f4b35bc80e7ea39,40,55),(0xd0e5f4c530f4c3a5785,41,44),(0x765a5fc87e9fe1b3a76,41,46),(0x8b8d46f1f975718d6e4,41,48),(0xa34bc240d445f3a2e4,41,54),(0xb59dbb767f6f2f33281,42,44),(0xb47718cb100986a6fae,42,54),(0xeab4408e5bf3246c87b6,43,44),(0xc3f5ae6d95d0a5f0735,47,53),(0x3e3af972bc5d4ff872b4,51,51)]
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
theorem conclusion : AffineWireTree.Solves t1092 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1092

namespace W113Vega13.C00.N1093
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1093
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1093.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x25a5aaa6f46f0c16b4382,0x110210001110,[.raw 2 0x35f7f57 10 0x1340133012f06013802]⟩,⟨2,0xa5deb8c3fa34b4f64ba6,0x110010000112,[.raw 2 0x35f7fd7 10 0x132020138012f012c06]⟩,⟨2,0x397a8bd8ed6c10fe5ee62,0x1010010000112,[.raw 2 0x1df7fd7 10 0x135020138012f012b06]⟩,⟨2,0x2d62f93af78484ca21cfc,0x100100121100,[.raw 2 0x37df75f 33 0x12b024b35019630192f322e192c02280227012632230a201e1d0a160a0d01961b]⟩,⟨2,0x8ccbf8990bc67716b94c,0x1000100211100,[.raw 2 0x1fdfd5f 27 0x12c0219333232322f192b022a012802276423141d0a1c1e197d17]⟩,⟨2,0x3852ed214e989a606998,0x10120101100,[.raw 2 0x3ddf75f 8 0x133020130020b04]⟩,⟨2,0x1af0f398f619a05f242a,0x1011011020011,[.raw 2 0x1d75ff5 33 0x4b35019630192f322e192c02280227012632230a201e1d0a160a0d01961b012b02]⟩,⟨2,0x2ea8b28937cbe7bbfc4e,0x1001201110001,[.raw 2 0x1f7d5fd 10 0x1380201340133012f06]⟩,⟨2,0xa1a7fd18ed9631770e10,0x1000100110102,[.raw 2 0x1fdf5df 10 0x1380135012b06012f02]⟩,⟨2,0x184ca1c3a10d99b0b7030,0x1101021010011,[.raw 2 0x177ddf5 8 0x130020b04013302]⟩,⟨2,0x2b30090b72c198b54a78,0x1101201010011,[.raw 2 0x177ddf5 23 0x5362d3414312d300127081f141d06131c126e13013302]⟩,⟨2,0x5b5452a9533143af8200,0x1001021010011,[.raw 2 0x1f7ddf5 34 0x1300201963706873304f1324b2d06d22b092a2228102706265a1e1e163c100eba19]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1093.length) := [(0x85c0a004bb65d07308534,3,26),(0x83bffdcf464ecf779712,3,38),(0x2b6f35f45ed482f7c9e92,3,40),(0x13fdae04705fc9a69638,3,41),(0x136e0f35f4cb8508bf658,6,39),(0xa2dfcc38bb0ca4ced1c0,9,39),(0x27ffc0279d9f78c5034f0,13,48),(0x11b0c3c90689aa5461336,13,54),(0x2d696583bf7e21cac999c,13,55),(0x26e351171ce956597cf6,14,54),(0x62b3099369e17782db3ec,16,48),(0x2a1f125208346eba3ffe4,16,54),(0xf96b1440d95f94191f40,16,55),(0x9e28aa154ba7632c4980,18,18),(0x2a51f3e0be346455f5a8,18,35),(0x3372065147202cf1ac6e8,18,44),(0x3cb1f69b8830ae74c8b16,20,51),(0x17862439d007b59392ac4,20,55),(0xabd679e892966588dde4,21,29),(0xe4ca717ab1906c4152f4,21,47),(0x2471bdd6573b506d7ea52,21,54),(0x92a3f1f87c386063db8,22,29),(0x18a5da23248454506ce36,22,51),(0xb6011035062ce1b4e608,23,29),(0x2333d434d11f607c41ff0,23,35),(0x8a321ecff850344abf3c,23,51),(0x1bbe13e2624a6a616c604,24,44),(0xc6996fc458e6f3780b00,25,29),(0x29f4cf37796b773a1d22,25,40),(0x380197dd79837456af16,25,45),(0x25e627e1bb7461de8915e,25,46),(0x1a68f332ff3642d797970,25,47),(0x40694fc4ba91e2fe3b0e2,25,48),(0xfb4950d7404a5f43b708,26,29),(0x2c20767487298074dfc78,26,35),(0x2492465227728d22f567a,26,44),(0x1d199bda2a8cbd80b03a,26,46),(0x3f02e24d8955b094e03ae,26,53),(0x1a55874fbfc08c1262ce,27,39),(0x6e961aa5ecf0c4cbd1ffa,27,53),(0x22201479fa2031f89bec8,28,29),(0x3efe50316faf0624abce,28,44),(0xff2e41d29661183c32bc,29,30),(0x34c6c4d24cbaa4064362,29,39),(0x517e2b4461f35b325b86,29,40),(0x112f0c30db75708dafca,29,41),(0x3530a834f889fecd0e5e,29,42),(0xc06acf8c07511a7e76e8,30,33),(0x1a85e066da494dff73f3e,30,46),(0x1d72d5bd2a4ae045da44,30,47),(0x149a127eb137a8cdab498,30,55),(0x3f58f21774ae5efab5ffe,31,47),(0xb4628b5b4de7a0392816,32,54),(0x40cc3cf8d8285fb6b78f0,33,35),(0x2fac7365a45c9c13baf8,33,36),(0x180993c24d0125f8d3700,33,43),(0x17d3a9cec725b175f3922,33,47),(0xa8351b223101ac278f0e,33,50),(0x54d049923846a2f4d8dda,33,52),(0x227a25c42d179dca47cec,33,55),(0x52aafa7b206d416f9bd0,35,42),(0x296b497b39e5ff8ea85,38,44),(0x8858a392e13df8139893,39,43),(0xd894748105af2628512,39,48),(0x11b5faa031ffa02b75841,39,54),(0x9b1a36817e293ae6726b,39,55),(0x2da3f29505d0d354d06e,40,44),(0x1e97b93588ef0349d6bf,40,54),(0x1f86e5e0e982a55a00f9,41,46),(0x56a5771ab2aca4727630,41,47),(0x14dcaf19d3d1ae9415a1b,42,44),(0x5c1ba3f4df8849cb32e,42,54),(0x5b1ba1318b1d672f3c9af,43,52),(0x106178d2a70eebe9da71ed,43,53),(0x1f18665e06bb300a263f7,46,51),(0x11e270982a12964332ace,48,55),(0xa3bd9ed87a47ba7d654a,50,53),(0xbd8a3daabb3244253580e,51,51),(0x35a0851017403a4a4294f,52,55),(0x3c5211995338213e08cc7,53,54)]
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
theorem conclusion : AffineWireTree.Solves t1093 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1093

namespace W113Vega13.C00.N1095
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1095
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1095.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x37e84bf0c6a332c884,0x1000200111100,[.raw 2 0x1fff55f 24 0x12c027d381932642f0329012801273c1d281b0a1901e113]⟩,⟨2,0xf648bdef733f0856de,0x100100121100,[.raw 2 0x37df75f 33 0x12b024b35019630192f322e192c02280227012632230a201e1d0a160a0d01961b]⟩,⟨2,0x2a49a38ab9cbf6000a,0x1000100121100,[.raw 2 0x1fdf75f 19 0x12c020532052f0220021d02190218020d0a0f]⟩,⟨2,0x22cda2153772edc1e,0x110010001112,[.raw 2 0x35f7f57 12 0x135012f012b060137020904]⟩,⟨2,0x49d07339fafd05d6b4,0x1010010000211,[.raw 2 0x1df7ff5 10 0x13502012b0209020606]⟩,⟨2,0x8d459b421a3df299d4,0x1010010000112,[.raw 2 0x1df7fd7 12 0x135020137012f012b020908]⟩,⟨2,0x3af5385fa60b5021f6,0x1000100110102,[.raw 2 0x1fdf5df 10 0x1370131012b06012f02]⟩,⟨2,0x15d051d1d7d1014994,0x10210101100,[.raw 2 0x3df775f 23 0x1330205362d3414312d300127081f141d06131c126e13]⟩,⟨2,0x4bf04f76f75f23240,0x110210001110,[.raw 2 0x35f7f57 12 0x1340133012f060137020904]⟩,⟨2,0x17009e5f6b149fd0a0,0x1001201110001,[.raw 2 0x1f7d5fd 12 0x13702090401340133012f06]⟩,⟨2,0x14e8f418563136b17c,0x1101021010011,[.raw 2 0x177ddf5 8 0x130020b04013302]⟩,⟨2,0x1e44679dff9b4f734e,0x1101201010011,[.raw 2 0x177ddf5 23 0x5362d3414312d300127081f141d06131c126e13013302]⟩,⟨2,0x17009e5f6b149fd0a0,0x111021010011,[.raw 2 0x357ddf5 19 0x532052f0220021d02190218020d0a0f013802]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1095.length) := [(0x232237981382b1440,1,39),(0x2c8db702187fcf435a,3,40),(0x5d553a036691f7ef12,3,41),(0x23f0f775175039b5fa0,6,52),(0x196b96ff478bd5309c6,13,47),(0x15ccf78f4e520f3ee2c,16,48),(0x589e2870e5fb95a08,16,54),(0xe4e36c4aa0ec39ff28,17,52),(0xa9e826afbb38c79a1e,17,56),(0x2fd5ad894599fa5f58,18,44),(0x60814064677da4ab12,18,53),(0xfc7e88b6a069db6f90,19,44),(0x74741de24681174c0,20,35),(0x730317dd17671f1320,20,54),(0xd1773295bd8d2846e4,21,29),(0x34ad435ecfb9dc2a85c,21,35),(0xd38d00f1e1344c3ba0,21,47),(0x2dfda05f74ba5779e12,21,56),(0x21dc603545b574f520,23,29),(0x2e8360f105a84c6c9a0,23,35),(0x9c677d1bf6e314f312,23,47),(0x163c960fe8aaf726592,23,56),(0x82043d1b69403b4510,25,25),(0x138c8c6a1822ec76288,25,29),(0x49932c43e11de554ac,25,44),(0x279710f1651aae24ba,25,53),(0xae09d17a06d7c9be18,26,29),(0x1539018b2f99a36d99c,26,35),(0x20598a631041e2aa802,26,44),(0x1319262111c7374cc38,26,47),(0x1ff1b7dfcb86f02e63a,26,56),(0xb9027ebe877ebea902,27,29),(0x91162c639f7d15fdd4,27,35),(0xfe4ce927f622637a84,27,52),(0x6b1828d1b958be51ce,27,53),(0x1880c0f925611513c38,27,56),(0x70c393f8b5e1fba826,28,29),(0x9ab7bf7a71b641276,28,53),(0xf314137fe542535e54,28,56),(0x8f91fa66c38ac8d0c2,29,30),(0x1e77d713434d00ed56,29,33),(0xc3397f8a8b98c3a15,29,38),(0x1a3e170482d6905f0c,29,40),(0x3e6b3b726b13b5c0f,29,41),(0x1071a63b9134fc2d084,29,46),(0x8ca6dbac4e0f3def5a,32,43),(0x25abc1fcebea10624a,32,50),(0xa1cc597966799adc3a,32,51),(0x142a2ec3fd45d5189b8,32,56),(0x15ad75a911e02484e5c,33,35),(0x9ec3eb9840a05a16d6,33,43),(0xda2ddeec756e92a1d2,33,44),(0x1a49579ee33da93df58,33,47),(0x497579dfccaa924962,33,56),(0x5b8892689cb7815668,35,38),(0x2bd253769cb2677070,38,56),(0x3d868bbab3c667f082,39,43),(0xbed91998c45be77a1,39,46),(0x21d2eb33ab26504355,39,47),(0x25d82039186c133ba3,39,48),(0x49e6a5c6626df066a,39,50),(0x1a8e2ba0fff2e3e740,39,51),(0xdeb9711052fb020e0,39,54),(0xfb36dae3f2dd6f178,40,43),(0x481bb88e8b3d956ed3,40,48),(0x1194674c2d91e9f760,41,44),(0x16b9093f6676b3d19e,41,46),(0xf94ce27d9e3a3c5d,42,47),(0x70118cbf017aebe346,43,52),(0x40c0a4cfe6845c45adc,43,53),(0x54865eec387e35767c,50,55),(0x306890e1c557c0d2639,51,51),(0xa9731d867ed315cd0f,52,54),(0x3d5417fa15206826318,53,54),(0x6cd3f7c4343a6f439b,53,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x4fda2f93b72181a9b4,![2,-2,-4,0,3,0,-3,3,0,-3,-1,1,-1])]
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
theorem conclusion : AffineWireTree.Solves t1095 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1095

namespace W113Vega13.C00.N1096
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1096
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1096.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0xd61623b229d140e512,0x1000100111200,[.raw 2 0x1fdf57f 10 0x12c0201320209020606]⟩,⟨2,0x1fc8eac7d6a5689a36,0x110010000112,[.raw 2 0x35f7fd7 12 0x132020137012f012c020908]⟩,⟨2,0xd62114636191dade5c,0x1010010000211,[.raw 2 0x1df7ff5 10 0x13502012b0209020606]⟩,⟨2,0x13c393efc2e4d82a4d8,0x1010010000112,[.raw 2 0x1df7fd7 12 0x135020137012f012b020908]⟩,⟨2,0x478797276a65f1cb3a,0x1000100110102,[.raw 2 0x1fdf5df 10 0x1370131012b06012f02]⟩,⟨2,0x12c6d5b2181b636f89a,0x100100121100,[.raw 2 0x37df75f 27 0x12b020f38143537301e2e012801270221021d02160215060d3c17]⟩,⟨2,0xb7a33cf36aee68beee,0x110210001110,[.raw 2 0x35f7f57 12 0x1340133012f060137020904]⟩,⟨2,0x47ab39c376a27c6484,0x1001201110001,[.raw 2 0x1f7d5fd 12 0x13702090401340133012f06]⟩,⟨2,0x2d7eb26331c094996e,0x1020110101100,[.raw 2 0x1fd775f 31 0x4b3703903503903303902c10280d2706261e1f1e161e141e1007b617013802]⟩,⟨2,0x3f5f595f2f87c688ca,0x1101201010011,[.raw 2 0x177ddf5 23 0x5362d3414312d300127081f141d06131c126e13013302]⟩,⟨2,0x1252a8932ce4b7a762,0x1101001210011,[.raw 2 0x177ddf5 32 0x1823837364b34032701e6230821081a1e1918133c12080e080d029d19013302]⟩,⟨2,0xdad8d0e2aa4353d4fa,0x1101021010011,[.raw 2 0x177ddf5 8 0x130020b04013302]⟩,⟨2,0x47ab39c376a27c6484,0x121001010011,[.raw 2 0x377ddf5 31 0x138024b3703903503903303902c10280d2706261e1f1e161e141e1007b617]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1096.length) := [(0x5df2403b325fef0328,0,25),(0x919711d8f3462c9d7f0,1,9),(0x627699e5d82618bea4,2,25),(0x4623f4d20560502a6e8,3,26),(0x91fd96c81622340fea,3,40),(0x85bf9af936aedad2a8e,6,52),(0x436f5ca974f896365f8,9,25),(0x26a2d3cba50e5b9bb78,13,47),(0x677312adbaedc84bd0,14,47),(0x3442523e4b5a008da48,16,48),(0x7a724b76e17f8a59c,17,35),(0xc485dd76cf3403b32e,17,47),(0xb7ecad1767344adbf2,18,44),(0x1e66a990d6e38851b6,19,44),(0x3c559d2940616557f8,20,29),(0x16ab37d9b2b3abfca5a,20,54),(0x9456224f23fc95a7f0,22,29),(0x3f110c642f4992d4fa,22,54),(0x43047d64292c181af90,23,35),(0x13abfa0f1d62dd73e30,24,44),(0x121a7a0f2ef89d6818,25,28),(0x28e1a47771f477c928,25,45),(0x4a4e0246934429733c,25,46),(0x222092cd72e84d18b0,25,48),(0x1475ae077e35d01f40a,25,55),(0x1ce01bcde257ed512b2,25,56),(0x1da8a77d87c7644b368,26,44),(0x2e4f2f3992b14ddf30,27,35),(0xa104bc9190958b28e6,27,53),(0x44a7eaeba347fb70b8,28,29),(0xcd4e6d3f46567ba2e0,28,35),(0x3303b257b3394c608,29,33),(0xec408b351f27a5634,29,39),(0x24dd7b50a788dd5b24,29,40),(0x15712abbe3746d287c,29,42),(0x8b775ec769635be8ac,29,45),(0x1aa51d9ca8b0f4f15a,29,46),(0x3aee1fe8f0172524b72,29,51),(0x2d5d4cfa30b51af4fa2,29,55),(0xe198bcb8c2431de5fc,30,43),(0x1309c05ff44ccbeb2a0,30,47),(0x23e1e8538938d4ccc9a,31,47),(0x7d666aa96588f360fc,31,53),(0x1a84009a788cf5f7de4,32,35),(0x111aef2518f785e6066,33,47),(0xa34b1a42276d2c5076,33,52),(0x56c7def582e97310c66,34,46),(0x7074dba4bed42e0ff1a,34,48),(0x3014f081c0787954092,34,56),(0xede034864ca02103ad8,35,43),(0x1258f74ea07036d22a74,36,43),(0x1d62cca02646b96ad52,36,56),(0x3b5dcde4c8bf5d222,38,47),(0x72c8d14d2c0eb3927f,39,43),(0x606101c5e3a319f0cc,39,51),(0xb1dca4572f515d5c54,39,54),(0xad008b50e4948f9965,40,44),(0x2c42f28185001eb40b,40,48),(0x4c8ba3fa4367e94bf4,40,54),(0xece7c1547bb77ccfe,40,56),(0x6de1d795f5928e03c9,41,47),(0x5d16476ce3cab1d8f9,42,44),(0xcc6e2d0fba2a73bb637,43,52),(0xbcef938258a695651c9,43,53),(0x485cdd6f033a8eddea1,43,55),(0x180269f0e8d0b16cd56,44,45),(0x108368f467136bfbd52,44,50),(0x3c053d1756aa16edfe7,46,51),(0xcd4a207e41f8046217,46,52),(0x49ca1dcdddbb2a7b571,48,52),(0x595f6e93761a4a7dcea,48,55),(0x73980b78f3110c7422f,51,51),(0x705dd4b33e889a10358,52,56),(0x114a2406473b8939c060,53,54),(0x2eeeb4e56e4746e1bdc,54,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x6b10418efb9d699b70,![2,2,2,0,-2,1,-2,-4,0,-2,1,3,-1]),(0x244f6d0b37f94cf64,![40,-35,-34,0,19,7,-21,14,-11,-21,-4,-1,-9])]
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
theorem conclusion : AffineWireTree.Solves t1096 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1096

namespace W113Vega13.C00.N1098
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1098
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1098.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x341b85e009c1a948,0x100101111200,[.raw 2 0x37dd57f 8 0x12b020604013102]⟩,⟨2,0x141c8022da3883dec,0x1000100121100,[.raw 2 0x1fdf75f 19 0x12c020532052f0220021d02190218020d0a0f]⟩,⟨2,0x35c8d9d4f4acd5024,0x10120101100,[.raw 2 0x3ddf75f 31 0x1330219356434323201af304b2f4b2b04280127322314190a121e0e01e119]⟩,⟨2,0x287ae806d57c3dc78,0x100100121100,[.raw 2 0x37df75f 8 0x12b020130020a04]⟩,⟨2,0x2500a027c44e5ce0e,0x110010000211,[.raw 2 0x35f7ff5 12 0x1320201350131012c020608]⟩,⟨2,0x52b1253bb9231d80,0x100100111200,[.raw 2 0x37df57f 8 0x12b020131020604]⟩,⟨2,0x1112e448850c2da2,0x1010010200111,[.raw 2 0x1df7fd5 10 0x1310224022306013502]⟩,⟨2,0x1b6e8f2e1e620a826,0x1210010000111,[.raw 2 0x1df7fd5 8 0x132020c04013502]⟩,⟨2,0x117e5471b802bb8e0,0x102101111000,[.raw 2 0x37dd57f 6 0x13502013102]⟩,⟨2,0xe6bb51a16efefa98,0x101101211000,[.raw 2 0x375dd7f 10 0x1350201310224022306]⟩,⟨2,0x270f406abb4e88776,0x110101001120,[.raw 2 0x35ddf5f 8 0x136020130022204]⟩,⟨2,0x1c36134f46d3ddef0,0x10110201100,[.raw 2 0x3dd7f5f 29 0x133020a361934052f5a23081d021a0a19021606130e12060e020d4619]⟩,⟨2,0xfabb1c9b3fef96e6,0x1001010110021,[.raw 2 0x1f775fd 8 0x130022204013602]⟩,⟨2,0x2652830980926972,0x1101001210011,[.raw 2 0x177ddf5 29 0xa361934052f5a23081d021a0a19021606130e12060e020d4619013302]⟩,⟨2,0xe14b5df6f7d54eb6,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13102013502]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1098.length) := [(0x14d30be9b34a5e15c,0,25),(0x7e30f871b5b803681c,0,34),(0x4ddf30d76c64a1634,2,20),(0xad0fbd729139ff48,2,34),(0x25595dc44387f813a6,2,52),(0x419211b3bb934cc38,6,20),(0x10c9fd0427b11d6ab4,6,52),(0x28b0e024d05881e1e,13,47),(0x23d794ad8c085b21c,13,48),(0x2626ba80b72c081b8,13,49),(0x2cb21b39500d6a19a,13,50),(0x187679f473b9340b0,14,47),(0x138648c7268480d78,14,52),(0x9132b323b0ecdd1fe,15,44),(0x701a41bb3731d71fa,15,47),(0x293ffc53081650588,16,44),(0x74eaa28001d6fdf2,16,45),(0x538436d609c51d07a,18,54),(0x2d4c79586ec79cf0,20,35),(0x3a3cd3e80ad2bd668,20,46),(0xe8f277a8a43441da,20,53),(0x1f931101e41629fda,20,54),(0x9f5bc5363560cae40,21,51),(0x81c455a5a6f8939be,22,47),(0x46d24917daca67af6,22,48),(0xecac5feaac7b3498,23,29),(0x7e909a523e03c8ae0,23,54),(0x1578200e539128bcd4,24,35),(0x90529583d29f09afe,24,44),(0x530c83f17541b8142,24,49),(0x2c251cff8ea5b91ee,24,54),(0x129128c21e4792814,25,25),(0x89a739084e875d5dc,25,35),(0x122675c4610fa8db2,25,49),(0x18895442df83a62a4,26,44),(0x8eb84371eefdd692,27,44),(0xbb26326cc72b1f04,27,51),(0xf3939c52f5fbeea8,29,32),(0x5603a86a4d18b9452,29,46),(0x4e742378dab27850,29,48),(0x42a23e8dc8746e760,29,51),(0x34d91940c45ca6166,29,54),(0x360d1bc8dc46feb7e,31,44),(0x33f1ccf44f803f712,32,47),(0x1c4ca11a09e6c565c,33,34),(0x593da570b496d427c,33,47),(0x175b01b9146ff04b4,33,52),(0x14ba3619235d711a8a,35,48),(0x1abc29310073d24e1c,35,52),(0x11772128070529d118,36,54),(0x7309bc58b2b9eed6,39,49),(0x5fbe5b8ca4f0c1c0,39,53),(0x5a021a2a24950393,39,54),(0x106eab5e2517362,40,40),(0xdbd7f3ec5b037321,40,45),(0xabf27d79b0d4e0a9,40,46),(0x16883c249995540f5,40,48),(0x11c456ac9f15903c,40,50),(0x72342368e239ea2d,41,44),(0xd3c92711a4f61c45,41,48),(0xb79682a3589b6901f,43,44),(0x24f06b5be5c50583e,44,45),(0xc1e3ff70b55d8c04f,44,50),(0x4d19b716ca8d5b36,45,51),(0xd04a394e98c7b3b6b,45,54),(0x9393e15c4485ac0c9,46,47),(0x1add06aa43c7636e2,46,48),(0xe6e153bf6ba78265b,46,51),(0xe3cf74449d0d7edf3,46,52),(0x10c35e14e5f9d8d5c1,47,50),(0x6e898c961dcede94d,47,52),(0x9e8d021d4a57f1acb,49,51),(0xb8c0502b4d908bdfd,49,52),(0xc48612c1e19576881,51,51),(0x94905cae92643c132,52,54),(0x121df428ba264b39b7,53,53)]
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
theorem conclusion : AffineWireTree.Solves t1098 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1098

namespace W113Vega13.C00.N1099
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1099
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1099.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x302136f,0x100101111200,[.raw 2 0x37dd57f 8 0x12b020604013102]⟩,⟨2,0x352c937,0x110010000211,[.raw 2 0x35f7ff5 12 0x1320201350131012c020608]⟩,⟨2,0x3ffbbe4,0x1210010000111,[.raw 2 0x1df7fd5 8 0x132020c04013502]⟩,⟨2,0x44f4da6,0x102101111000,[.raw 2 0x37dd57f 6 0x13502013102]⟩,⟨2,0x77e16e4,0x1001020110001,[.raw 2 0x1f7f5fd 12 0x1360201340133012f020608]⟩,⟨2,0xc4a6d9,0x210010000111,[.raw 2 0x3df7fd5 8 0x132020135020c04]⟩,⟨2,0x1aae22d,0x1201101111000,[.raw 2 0x1f5d57f 8 0x135020c04013202]⟩,⟨2,0x5ae6089,0x100100121100,[.raw 2 0x37df75f 8 0x12b020130020a04]⟩,⟨2,0x10de768,0x100100111200,[.raw 2 0x37df57f 8 0x12b020131020604]⟩,⟨2,0x402efd3,0x1000100111200,[.raw 2 0x1fdf57f 12 0x12c02013501320131020608]⟩,⟨2,0x1a549fc,0x1000100121100,[.raw 2 0x1fdf75f 19 0x12c020532052f0220021d02190218020d0a0f]⟩,⟨2,0x3b82ced,0x1010010200111,[.raw 2 0x1df7fd5 10 0x1310224022306013502]⟩,⟨2,0x459c97f,0x110101021110,[.raw 2 0x35ddf57 12 0x134012f012e020608013602]⟩,⟨2,0x7525d3b,0x10120101100,[.raw 2 0x3ddf75f 31 0x1330219356434323201af304b2f4b2b04280127322314190a121e0e01e119]⟩,⟨2,0x13d580c,0x110120001110,[.raw 2 0x35dff57 12 0x1340133012f060136020604]⟩,⟨2,0x38cdec7,0x10110201100,[.raw 2 0x3dd7f5f 19 0x133020a34052f1423021d0219021504120f0f]⟩,⟨2,0x27637ab,0x1101001210011,[.raw 2 0x177ddf5 19 0xa34052f1423021d0219021504120f0f013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1099.length) := [(0xc5bf6,0,0),(0x18b5a1,0,1),(0x18b992,0,2),(0x18b97a,0,3),(0x18b737,0,4),(0x18b784,0,5),(0x18bb1c,0,6),(0x18bbba,0,7),(0x18bc9d,0,8),(0x18b629,0,9),(0x18baab,0,10),(0x18b9dc,0,11),(0x18b723,0,12),(0x12482ec8,0,52),(0xc5d09,1,1),(0x18ba59,1,2),(0x18b901,1,3),(0x18b5fe,1,4),(0x18baa1,1,5),(0x18baf5,1,6),(0x18b90b,1,7),(0x18bc88,1,8),(0x18b9cc,1,9),(0x18ba1c,1,10),(0x18ba51,1,11),(0x18b63e,1,12),(0xc5ca9,2,2),(0x18b8b7,2,3),(0x18b996,2,4),(0x18b867,2,5),(0x18ba31,2,6),(0x18b87c,2,7),(0x18ba2e,2,8),(0x18b8f8,2,9),(0x18b89e,2,10),(0x18bb1b,2,11),(0x18b92b,2,12),(0x5acc562,2,39),(0xc5c6c,3,3),(0x18b999,3,4),(0x18b94e,3,5),(0x18b9a5,3,6),(0x18b92b,3,7),(0x18b9b5,3,8),(0x18b9b0,3,9),(0x18b991,3,10),(0x18b9aa,3,11),(0x18b954,3,12),(0x2b91f1d3,3,15),(0x2811583a,3,18),(0x43bfa5f0,3,43),(0xcaacf18,3,45),(0x452418d1,3,52),(0x4720f6aa,3,54),(0xc5b8d,4,4),(0x18b90e,4,5),(0x18ba6b,4,6),(0x18bb50,4,7),(0x18bb42,4,8),(0x18b7b2,4,9),(0x18ba64,4,10),(0x18ba71,4,11),(0x18b75d,4,12),(0xc5e80,5,5),(0x18b931,5,6),(0x18b853,5,7),(0x18b7d0,5,8),(0x18bd40,5,9),(0x18b8a8,5,10),(0x18b8dd,5,11),(0x18ba6e,5,12),(0xc5bad,6,6),(0x18b8e3,6,7),(0x18b71d,6,8),(0x18b98b,6,9),(0x18b99f,6,10),(0x18b736,6,11),(0x18ba9c,6,12),(0x2f7700,6,39),(0x88b94c80,6,52),(0xc5cc2,7,7),(0x18b84e,7,8),(0x18b8e0,7,9),(0x18b91e,7,10),(0x18b7d9,7,11),(0x18bb37,7,12),(0xc5b81,8,8),(0x18b928,8,9),(0x18b95c,8,10),(0x18b661,8,11),(0x18bbe5,8,12),(0xc5e71,9,9),(0x18b91a,9,10),(0x18b88b,9,11),(0x18b877,9,12),(0xc5c4e,10,10),(0x18b75f,10,11),(0x18ba4b,10,12),(0xc5e4d,11,11),(0x18b9ec,11,12),(0x2276ed28,11,44),(0xc5bad,12,12),(0x58785b96,12,50),(0x231f2cde,14,47),(0x4132ce5,14,51),(0x21551345,15,44),(0x13cfde85,16,47),(0x19036764,17,44),(0x27930a,18,29),(0x280f5db,18,44),(0x5bbce42,18,46),(0x74c6d8d,18,48),(0x4be668b,18,51),(0x28e4a21,19,44),(0x12adffa,21,47),(0x2cadaa2,21,51),(0xa330896,21,52),(0xe37b2e,22,47),(0x15ebe797,22,51),(0x5b1804,23,29),(0x1643c55c,24,35),(0x1657373,26,47),(0x5f6917d,27,44),(0x169d1345,28,47),(0x48dd952,29,31),(0x294c20d,29,32),(0x44ee47f,29,33),(0x9d4897,29,38),(0x7dd74e,29,40),(0x33abf4,29,41),(0x2f6d6c,29,42),(0x23177a4c,29,43),(0xd3734,31,39),(0x57c58c6,31,51),(0x10803d64,32,51),(0x860a12,33,39),(0x55efdb5,33,47),(0x3d641535,34,44),(0x15d22b80,34,46),(0x2352a8dc,34,48),(0x18b26820,35,47),(0xacedf79b,35,48),(0x2ef721b3,35,52),(0x3c9aee6,35,54),(0x1adad50,36,46),(0x10a7e0ef,36,49),(0xa408b29,36,50),(0x15890e6f,37,44),(0x7402e6,39,46),(0x7dfcee,39,49),(0x5d5f72,39,50),(0x2ec66ac,40,48),(0x108267d,40,50),(0x3ae46d40,44,50),(0x52f7344e,44,53),(0x2c961676,49,52),(0x18a50a06,51,51)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x2f8b25,![17,13,-2,0,2,-8,-4,6,5,-1,17,-40,10]),(0x1b43ba,![19,23,26,0,3,-25,-27,-3,-7,-40,1,20,-5]),(0x96b76,![25,-40,-19,0,21,-19,2,20,-5,-29,-1,1,1]),(0x891ad,![40,34,2,0,27,-6,-31,-10,-34,7,2,-29,24]),(0x56e30,![24,-40,-12,0,26,-16,-38,13,-16,18,15,-9,3]),(86046,![15,-6,17,0,2,-40,5,3,15,-35,2,11,2]),(42828,![3,-34,-35,0,17,19,20,8,17,-13,-32,28,-40]),(0x746cb,![27,25,-26,0,39,-18,22,-27,-15,12,-40,0,39])]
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
theorem conclusion : AffineWireTree.Solves t1099 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1099

namespace W113Vega13.C00.N1104
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1104
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1104.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x700398dfbffe5d639d60,0x20110101100,[.raw 2 0x3fd775f 8 0x133020137020c04]⟩,⟨2,0x2be845c945bebc70c090,0x1020110101100,[.raw 2 0x1fd775f 13 0x1350133012c01250209013702]⟩,⟨2,0x58eff8d6f241eb917854,0x1000110121100,[.raw 2 0x1fd775f 31 0x4b35193319323230322c642b0128012703260196241e191e1801c819013702]⟩,⟨2,0xfdf9bfce506b3e28b88,0x10120101100,[.raw 2 0x3ddf75f 8 0x133020130020b04]⟩,⟨2,0x7855dc22b0cf7775cd34,0x100100111200,[.raw 2 0x37df57f 32 0x12b024b3832364b35643401963001c82c012a04270a1f281d1e15500e02c519]⟩,⟨2,0x56f09e88a091413ce88,0x1000100211100,[.raw 2 0x1fdfd5f 27 0x12c0219344b32192f192b012a0129032732230a1d141c1e197d17]⟩,⟨2,0x6b11bcacd758de02054,0x1000100121100,[.raw 2 0x1fdf75f 19 0x12c020532052f0220021d02190218020d0a0f]⟩,⟨2,0x67eda24006c5358c724,0x1011011000211,[.raw 2 0x1d75ff5 32 0x4b3832364b35643401963001c82c012a04270a1f281d1e15500e02c519012b02]⟩,⟨2,0x194aade767e18831784,0x111011020011,[.raw 2 0x3575ff5 19 0x532052f0220021d02190218020d0a0f012c02]⟩,⟨2,0x221a661d754055055cc4,0x1011011020011,[.raw 2 0x1d75ff5 33 0x19364b3519341931019630642e192c022803271e1d14190a15320d01fa1b012b02]⟩,⟨2,0x5aa9279f5a07a92e5060,0x110010000112,[.raw 2 0x35f7fd7 34 0x132023238323501af347d3002f72c012a0427141f501d14190a170a15781203901b]⟩,⟨2,0x63a8faa0562b458b2ec8,0x110020000111,[.raw 2 0x35fffd5 21 0x13202193419336430322c322b022803270a1d4b11]⟩,⟨2,0x1c4d84abce683f67b08c,0x110010000211,[.raw 2 0x35f7ff5 29 0x132020f38053614341430322c01270421061d02190217021510113719]⟩,⟨2,0x2547f44ece498637ff5c,0x1101021010011,[.raw 2 0x177ddf5 8 0x130020b04013302]⟩,⟨2,0x1143b00747a8a6d1a324,0x1001010120011,[.raw 2 0x1f777f5 12 0x1300222040136012f012c06]⟩,⟨2,0x2296c88ee9e3a47f7330,0x1001010121011,[.raw 2 0x1f77775 12 0x130012f012c022208013602]⟩,⟨2,0x26e496fe6fcbfe44950,0x110100120100,[.raw 2 0x35df7df 12 0x1360222040130012f012c06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1104.length) := [(0x79f9af0da4ee7e0d470,1,18),(0x1deeb4fb2433340a6f20,1,19),(0x90e95c4cd72b00cedfd0,1,23),(0x14279ca3957c4cf1e5828,1,31),(0x2a1dacfe059c5d1ae61c,3,41),(0xfb7088d3349246a17798,13,47),(0x41e186eae9b29e3b07c0,13,48),(0xbd13007f20bab2265eac,13,53),(0xa785f7fbea07fecb2b9c,14,50),(0x158254d9012705da7580,14,53),(0xcbedcc184c59e2ca3efc,15,44),(0xdc37f13fbafe6cb17c84,16,44),(0x38fdb971c6830b994e70,16,53),(0x981d58937c24366c0e1c,16,56),(0x18200b4f9d1ac629134,17,39),(0x1d2bbc3e86a6fcb905c4,17,53),(0x5143ac9b7d4faece0768,18,29),(0x8b41dbcb43f1817bd0c4,18,48),(0x4621dad97873cdcdd7c,18,53),(0xb6a2ef01c3974aa34590,19,34),(0xa87c1e770b1e5e946f50,19,36),(0x22766250e90ff75fb02,19,39),(0x415adfb4b63bf2486f24,19,51),(0x4fb5fee9f763879c644c,19,53),(0x250a7d948b974976e244,20,43),(0x9bd486d782fcfeaa19d0,20,56),(0xafe968199b8fa1ed1f4,21,39),(0x16482166ad19a2ca9eb0,21,43),(0x5c97a6ac8bbcecbe72e8,21,47),(0x1b8c9e3027037f7be60c8,22,36),(0x659e8b26cea75acf3754,22,47),(0x9ee09ced58852944a280,22,48),(0x1192228589d443858d924,23,56),(0xd7bd5bb9dd90547f130,24,25),(0x2d1e66a2b5ed5e2dca570,24,35),(0x1ceb758090377098f64cc,24,44),(0x55dd8823c63d8b4c7908,24,56),(0x8c6889902c2ed53540f0,25,25),(0x529c430b9a512ceb4240,25,34),(0x11e33129b8109eccf478,25,36),(0x81aad4304975ed4788e8,25,47),(0x149772f29f32099f60758,25,51),(0x9d248781b456405985c,26,39),(0xbb601dd92281aa0d8890,26,44),(0x100153d49f90dc0f4469c,26,47),(0x63076cfb48cf7ada88c,27,39),(0x848d166e4b8e13107dd0,29,29),(0xb23a3afcf346806996a8,29,36),(0x2635f26c7326d4237340,29,51),(0x1eec9748e666c4756e0,30,39),(0xd80c2121cd91f2b0e8ec,30,44),(0x7e7c952c3548172a0e58,31,34),(0x52f13654d0c71969566,31,39),(0x189125076bbb1aa6b07e4,31,44),(0x5f0d2daa0d8bd5dc170,33,39),(0xcfd54be195383b7c2b04,33,43),(0xb064439f6b6e1d3bb73c,33,47),(0xd1b5e18c2f9b73743798,34,56),(0x1354127b2dc19ffc7618,35,40),(0x1a5364c299bcbec731648,35,45),(0x533e20692b75faabd324,35,48),(0x6dec1cb521932fd904918,36,52),(0xabc963a79554d652cb,39,39),(0x320c1a0e700d54ca2af,39,43),(0xdfb2f9babe8d8cad933,39,52),(0xc48b9ccf38349c6f90d,39,56),(0x2289825a21e5885b4e3e,40,44),(0x298c95037d5b23978e9e,40,47),(0x296c9449d056639e018,40,55),(0x29a08878a5c9b2116fb0,41,44),(0x78691ab502284c11a8,41,56),(0x14850bc1692de4e4390,42,50),(0x2605c2f2057e7d1b54bb2,50,50),(0x2eea2e079d8b3b51d72f4,51,52),(0x15af29383b74b920ed72e,51,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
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
theorem conclusion : AffineWireTree.Solves t1104 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1104

namespace W113Vega13.C00.N1106
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1106
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1106.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x7d63a67,0x1000100121100,[.raw 2 0x1fdf75f 19 0x12c020532052f0220021d02190218020d0a0f]⟩,⟨2,0x407e5e0,0x1000100111200,[.raw 2 0x1fdf57f 10 0x12c0201320209020606]⟩,⟨2,0x72615aa,0x1000100211100,[.raw 2 0x1fdfd5f 23 0x12c02193732346432192b01290427141c1e190a137d13]⟩,⟨2,0x1f1f624,0x1020110101100,[.raw 2 0x1fd775f 29 0x3903903903303db2c13280d2703261e1f1e151e141e1007b615013702]⟩,⟨2,0xe7d9787,0x20110101100,[.raw 2 0x3fd775f 10 0x1330201380137013106]⟩,⟨2,0x62de091,0x1010010000211,[.raw 2 0x1df7ff5 10 0x13902012b0209020606]⟩,⟨2,0xa3617a9,0x210010000111,[.raw 2 0x3df7fd5 8 0x132020138020904]⟩,⟨2,0x1750d58,0x2010010000111,[.raw 2 0x3df7fd5 8 0x139020138020904]⟩,⟨2,0x237d20c,0x110101020100,[.raw 2 0x35ddfdf 12 0x136020130012f012c022208]⟩,⟨2,0x34b7c6e,0x1001010121011,[.raw 2 0x1f77775 12 0x130012f012c022208013602]⟩,⟨2,0x9b95f1,0x1121001010011,[.raw 2 0x177ddf5 10 0x1380137013106013302]⟩,⟨2,0x2f1c66,0x121001010011,[.raw 2 0x377ddf5 29 0x1370203903903903303db2c13280d2703261e1f1e151e141e1007b615]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1106.length) := [(0x33840,0,0),(0x66d95,0,1),(0x66cfd,0,2),(0x66c9c,0,3),(0x67136,0,4),(0x66d4c,0,5),(0x66d5e,0,6),(0x66de1,0,7),(0x66cc4,0,8),(0x66d8c,0,9),(0x66bdd,0,10),(0x66d9d,0,11),(0x66dab,0,12),(0x336c3,1,1),(0x66e35,1,2),(0x66e55,1,3),(0x66ca4,1,4),(0x66e2c,1,5),(0x66e04,1,6),(0x66d49,1,7),(0x66f16,1,8),(0x66dee,1,9),(0x66fe8,1,10),(0x66dca,1,11),(0x66d74,1,12),(0x16309413,1,18),(0x1dfb8569,1,20),(0x2929d8d7,1,24),(0x4300665,1,34),(0x18071a3e5,1,36),(0x28f6e944,1,51),(0x33712,2,2),(0x66e37,2,3),(0x66d3b,2,4),(0x66e41,2,5),(0x66e49,2,6),(0x66e1c,2,7),(0x66e4b,2,8),(0x66e48,2,9),(0x66e76,2,10),(0x66e4c,2,11),(0x66e30,2,12),(0x33731,3,3),(0x66cba,3,4),(0x66e66,3,5),(0x66e62,3,6),(0x66e61,3,7),(0x66e5e,3,8),(0x66e53,3,9),(0x66e4d,3,10),(0x66e5b,3,11),(0x66e5f,3,12),(0x33866,4,4),(0x66cf3,4,5),(0x66d37,4,6),(0x66cd5,4,7),(0x66d4c,4,8),(0x66d34,4,9),(0x66d95,4,10),(0x66d27,4,11),(0x66cab,4,12),(0x33714,5,5),(0x66e19,5,6),(0x66e13,5,7),(0x66e4f,5,8),(0x66e17,5,9),(0x66e7b,5,10),(0x66e09,5,11),(0x66e24,5,12),(0x33708,6,6),(0x66dfd,6,7),(0x66e42,6,8),(0x66dfb,6,9),(0x66e79,6,10),(0x66df9,6,11),(0x66e0a,6,12),(0x33684,7,7),(0x66f1d,7,8),(0x66dec,7,9),(0x6702a,7,10),(0x66db4,7,11),(0x66d62,7,12),(0x336c5,8,8),(0x66e61,8,9),(0x66cdb,8,10),(0x66e73,8,11),(0x66f1b,8,12),(0x8913671a,8,44),(0x336f0,9,9),(0x66ead,9,10),(0x66df1,9,11),(0x66dd8,9,12),(0x2b2f1a1b,9,29),(0x335c9,10,10),(0x66ee6,10,11),(0x66fca,10,12),(0x336ed,11,11),(0x66dcc,11,12),(0x336be,12,12),(0x27254acb,13,47),(0x8b0f4fa,13,53),(0x56f73c9,14,47),(0x103a789b,15,44),(0x550a999,15,53),(0x3cc2063,15,57),(0x9de8e3,17,39),(0x179512b6,17,44),(0x61c9d33,19,47),(0xb4d103,21,39),(0x35716e2,21,47),(0x35772f,22,39),(0x5a96b91,23,47),(0x4a760672,24,35),(0x4dfd19c,24,44),(0x358907d,24,53),(0x952e884,24,55),(0x8821a1a,25,47),(0x10a5640d,26,47),(0x1f09664,27,29),(0x6c753f,27,39),(0xe9c790b,27,51),(0x59533b7,28,44),(0x8c5c239,29,29),(0x7ef13,29,39),(0x1c69ae07,29,43),(0x1a7fc54,29,49),(0x1760aab8,29,51),(0x6b0b3e6,30,57),(0x2431c9,31,34),(0x712923,33,39),(0x11cfa02e,33,47),(0xcc77ad75,34,43),(0xc4b433b6,34,48),(0x94cc7ec2,34,50),(0xa18e1c25,34,52),(0xda057313,35,36),(0x4003f9a,35,39),(0x3c7d4c75,35,48),(0x4c4b3cd,35,56),(0x19b5ec7a,35,57),(0x56b9a78,36,43),(0x51a01045,36,52),(0x5833c,38,53),(0x153b54,39,39),(0x7c7c94e,39,43),(0x1e70002,39,49),(0x651fe5,39,50),(0x2b58f47,39,52),(0x289f8a,41,53),(0x7025d7f0,43,51),(0x5ec44697,43,56),(0x1d7599c4,43,57),(0x3dc6aa5,44,45),(0xfb68bae,47,55),(0x10319797,48,48),(0x389bb17c,48,51),(0x18932e3c,48,56),(0xb98ef6a,49,51),(0xf951b5,49,56),(0x1a64f26e,50,51),(0xe213fa7,50,52),(0x1edbbb17,50,56),(0x1abb9f25,50,57),(0x674cee03,51,52),(0x7025079,51,55),(0x3674f846,52,56),(0x641012d,53,56),(0x47875e55,55,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x11cac3c,![4,3,-1,0,-3,4,-2,0,4,0,-3,-1,-1]),(0x46534,![15,-22,-1,0,-8,-4,-4,-26,19,-7,40,-10,-21])]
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
theorem conclusion : AffineWireTree.Solves t1106 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1106

namespace W113Vega13.C00.N1107
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1107
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1107.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x1f6475e,0x1000100121100,[.raw 2 0x1fdf75f 19 0x12c020532052f0220021d02190218020d0a0f]⟩,⟨2,0x110dee94,0x1000100111200,[.raw 2 0x1fdf57f 10 0x12c0201320209020606]⟩,⟨2,0xe7d9787,0x20110101100,[.raw 2 0x3fd775f 10 0x1330201380137013106]⟩,⟨2,0x1f1f624,0x1020110101100,[.raw 2 0x1fd775f 13 0x1350133012c01250209013702]⟩,⟨2,0x237d20c,0x110101021100,[.raw 2 0x35ddf5f 12 0x136012f012c060130022204]⟩,⟨2,0xa3617a9,0x210010000111,[.raw 2 0x3df7fd5 8 0x132020138020904]⟩,⟨2,0x3b8b7e7,0x1210010000111,[.raw 2 0x1df7fd5 10 0x1380132013106013902]⟩,⟨2,0x22c2531,0x1010010200111,[.raw 2 0x1df7fd5 10 0x1310224022306013902]⟩,⟨2,0x1be10d1,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13102013902]⟩,⟨2,0x9b95f1,0x1121001010011,[.raw 2 0x177ddf5 10 0x1380137013106013302]⟩,⟨2,0x34b7c6e,0x1001010121011,[.raw 2 0x1f77775 12 0x130012f012c022208013602]⟩,⟨2,0x2f1c66,0x121001010011,[.raw 2 0x377ddf5 13 0x1370201350133012c01250209]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1107.length) := [(0x3382a,0,0),(0x66d8f,0,1),(0x66cfa,0,2),(0x66cd6,0,3),(0x67128,0,4),(0x66d86,0,5),(0x66d81,0,6),(0x66dd0,0,7),(0x66cb5,0,8),(0x66db3,0,9),(0x66bd5,0,10),(0x66d71,0,11),(0x66de5,0,12),(0x336d3,1,1),(0x66e52,1,2),(0x66e55,1,3),(0x66c70,1,4),(0x66e0e,1,5),(0x66e07,1,6),(0x66d5e,1,7),(0x66f13,1,8),(0x66df5,1,9),(0x67006,1,10),(0x66de2,1,11),(0x66d6a,1,12),(0x16309413,1,18),(0x1dfb8569,1,20),(0x2929d8d7,1,24),(0x4300665,1,34),(0x18071a3e5,1,36),(0x28f6e944,1,51),(0x33735,2,2),(0x66e52,2,3),(0x66cea,2,4),(0x66e22,2,5),(0x66e29,2,6),(0x66e34,2,7),(0x66e47,2,8),(0x66e27,2,9),(0x66e85,2,10),(0x66e41,2,11),(0x66e49,2,12),(0x3372f,3,3),(0x66cd8,3,4),(0x66e40,3,5),(0x66e37,3,6),(0x66e5e,3,7),(0x66e49,3,8),(0x66e2f,3,9),(0x66e51,3,10),(0x66e51,3,11),(0x66e49,3,12),(0x3388e,4,4),(0x66d47,4,5),(0x66d46,4,6),(0x66caa,4,7),(0x66d57,4,8),(0x66d41,4,9),(0x66d63,4,10),(0x66ce9,4,11),(0x66ce1,4,12),(0x33710,5,5),(0x66e0a,5,6),(0x66e02,5,7),(0x66e58,5,8),(0x66e03,5,9),(0x66e61,5,10),(0x66e11,5,11),(0x66dfe,5,12),(0x33709,6,6),(0x66dfd,6,7),(0x66e44,6,8),(0x66dfd,6,9),(0x66e82,6,10),(0x66e12,6,11),(0x66df3,6,12),(0x3368b,7,7),(0x66f1d,7,8),(0x66ded,7,9),(0x6703f,7,10),(0x66dc9,7,11),(0x66d5b,7,12),(0x336d2,8,8),(0x66e63,8,9),(0x66cd2,8,10),(0x66e8c,8,11),(0x66ee8,8,12),(0x336f1,9,9),(0x66ebc,9,10),(0x66e0a,9,11),(0x66dbe,9,12),(0x335d7,10,10),(0x66f04,10,11),(0x66fbc,10,12),(0x33705,11,11),(0x66dca,11,12),(0x336aa,12,12),(0x5c08ff8,13,47),(0x29a6a251,13,53),(0x137ddb5b,14,47),(0x2026aec6,15,44),(0xd687f77,15,53),(0x9de8e3,17,39),(0x195ec20,18,47),(0xc1a97c3,18,57),(0x2af98923,20,44),(0x14d28cd1,20,57),(0x152bcf1,21,39),(0x40080,22,39),(0xbf6df81,22,47),(0x5e1f56c,22,57),(0x4a760672,24,35),(0x3e179db,24,44),(0x952e884,24,55),(0xe835830,25,47),(0x3662301,26,47),(0xca3877c,26,53),(0x1f09664,27,29),(0xda1e013,27,51),(0x1fc10da,27,53),(0xb111a47,28,44),(0x8c5c239,29,29),(0x3965c2,29,39),(0x1c69ae07,29,43),(0xc631fda,29,44),(0x13b7bc02,29,47),(0x173f8961,29,49),(0x1760aab8,29,51),(0x1423154f,29,57),(0x595aebf,30,53),(0x2431c9,31,34),(0xa212077,31,53),(0x184b310,32,53),(0x3fb274,33,39),(0xfa98f9,33,51),(0x718fc709,34,43),(0xc4b433b6,34,48),(0xefb4652e,34,50),(0xa18e1c25,34,52),(0xda057313,35,36),(0x1e1f560,35,39),(0x3c7d4c75,35,48),(0x4c4b3cd,35,56),(0x56b9a78,36,50),(0x51a01045,36,52),(0x153b54,39,39),(0x4c47eb7,39,43),(0x1e70002,39,49),(0x4f3384e,39,50),(0x2b58f47,39,52),(0x11000158,43,44),(0x5d6e0cbd,43,51),(0x73a7ff7a,43,56),(0x69e83ca,47,47),(0x19d91d32,47,55),(0x10319797,48,48),(0x389bb17c,48,51),(0x18932e3c,48,56),(0xe0b6dd8,49,51),(0xf951b5,49,56),(0x2d1cbda1,50,51),(0xe213fa7,50,52),(0x9f80234,50,56),(0x674cee03,51,52),(0x48fd20b,51,55),(0x3674f846,52,56),(0xa8b56f9,53,57),(0x47875e55,55,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x11cac3c,![4,3,-1,0,-3,4,-2,0,4,0,-3,-1,-1]),(0x46534,![15,-22,-1,0,-8,-4,-4,-26,19,-7,40,-10,-21])]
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
theorem conclusion : AffineWireTree.Solves t1107 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1107

namespace W113Vega13.C00.N1108
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1108
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1108.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0xe194586dae0180ac,0x100100111200,[.raw 2 0x37df57f 8 0x12b020131020604]⟩,⟨2,0x2298f621035df90a,0x1000200111100,[.raw 2 0x1fff55f 24 0x12c027d371932642f0329012801273c1d281b0a1901e113]⟩,⟨2,0x767529fa3e7d0ed0,0x1000120110100,[.raw 2 0x1fdf5df 23 0xf370a360532052c0a22021d04190218020d0f13012f02]⟩,⟨2,0x880c19ed7e9641e,0x110101021100,[.raw 2 0x35ddf5f 12 0x136012f012c060130022204]⟩,⟨2,0xfee8ddacdd105e96,0x1000210101100,[.raw 2 0x1ff775f 22 0x13702012a01290128012701261421461d141a01af11]⟩,⟨2,0x15e5443f7f167f76,0x10120101100,[.raw 2 0x3ddf75f 8 0x133020130020b04]⟩,⟨2,0x2776a3901ba5c002,0x110010000211,[.raw 2 0x35f7ff5 10 0x13202012c0209020606]⟩,⟨2,0x911d113d7bbdd21a,0x110010000112,[.raw 2 0x35f7fd7 21 0x13202053705340530052f0f2c041d021504120f11]⟩,⟨2,0x8e9cb710478dd18e,0x110020000111,[.raw 2 0x35fffd5 21 0x13202193419336430322c322b022803270a1d4b11]⟩,⟨2,0x3f64ae412dcf7ef0,0x1001010120011,[.raw 2 0x1f777f5 12 0x1300222040136012f012c06]⟩,⟨2,0x19ae72f5cfae079a,0x1001010121011,[.raw 2 0x1f77775 12 0x130012f012c022208013602]⟩,⟨2,0x32755c8410752bd0,0x111021010011,[.raw 2 0x357ddf5 19 0x532052f0220021d02190218020d0a0f013702]⟩,⟨2,0x143512db958f3190,0x1001020110011,[.raw 2 0x1f7f5f5 12 0x13002220401370136012f06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1108.length) := [(0x38303d6edc18c1bd4,1,20),(0x12f79085c3b43a1cc,13,35),(0x3cb94f01d940c804,13,47),(0x1c368df312eaba90,14,39),(0x13a04d64ca7dde7f8,16,43),(0x5df1ee38a138959c,16,44),(0xaa24fbfcdb7e3eb8,16,53),(0x1bfe586fd63b5cc,17,39),(0xaf4a53e281671d6a,17,43),(0xc38000d34c40347c,18,35),(0x259457573541175a,18,46),(0xee66284a8ed96a06,18,47),(0x15ca8fe4da5b6cef0,18,53),(0xdc137aed0ac966b8,19,35),(0x3a31c46c4db929d8,20,25),(0xa5251c0905757a7a,20,43),(0xb060e5fce31234,20,52),(0xa789c7aa523172a2,20,55),(0x8a1f767d15d6de8,21,39),(0x80c629f3030a0ce6,21,47),(0x116611b87c4012c70,21,55),(0x7e37962793f3fa28,22,50),(0x4d18fc3c8d510,22,53),(0x1e7f0d6041b0751a,23,47),(0xb06642e303b5d4a8,24,29),(0x30f8a1b69abd892d6,24,55),(0xb9d0e8e047502cb0,25,25),(0x1484ff0114dd1b5f4,25,29),(0x178ab225cf7b26b78,25,47),(0x656d3f7e3b0a26c2,25,51),(0x30c5c620a136fe93e,25,55),(0x1044ad0d39f07dff8,26,35),(0x48edc6245de40cd6,26,44),(0xfb9a6dae5566c8dc,26,46),(0x955465461e3bd5cc,26,47),(0x34d3ab6653e57f78,27,29),(0xa4fcdefb0788aa6,27,39),(0xa86361d00d7be3c8,28,29),(0x89739910797d945a,28,44),(0x102413171b50d8d3c,29,29),(0xeda0181010894e98,29,32),(0xda274161be8ea76,29,39),(0x13f730c4f4aab9fc,29,42),(0x32849fbfab97d64ee,29,43),(0x10109c74d570a538,29,46),(0xfafa07e37a796da4,29,51),(0x7a39353c26d91cf0,29,52),(0x15fc2b69b0046eaa4,30,44),(0xee0a971dc8314522,30,55),(0x81ae4c35482c2a3c,31,53),(0x22f8831b8fe4a8ba0,33,35),(0x92447bce36ed42a,33,39),(0x6db1a6b75e021f44,33,47),(0x7c3658810de86a86a,34,48),(0x9094e5f7bfec6fcc,35,38),(0x11f62d9990bd9b56,35,41),(0x6c1d026d81c860c,35,42),(0x391f0f235edb3056,38,44),(0x109d0cba01141ca0,38,55),(0x74ceca3965a96d,39,39),(0xa7e763fa54fc73c,39,44),(0x168282e53a23894f,39,49),(0xd225992a524c53c,39,50),(0x3849f2ce181dd804,39,52),(0xde04877508cef3f,40,44),(0x6f3db80dccb8337,40,47),(0x57a914623111a5f,40,48),(0x16166ee68fb9d717,40,53),(0x712fc1c662e4cb1e,41,44),(0x2d95ede8a123d490,41,52),(0x189ef7a22fcb8920,42,50),(0xf3bda3758060888,42,53),(0x1271fc9bbb5c0963a,43,46),(0x294ea948dff7e6a19,46,55),(0x9bacd151be0b3437,48,52),(0x2a2471bc8ce450035,50,50),(0x4d1971611c1a27c71,51,52),(0x19c79d3640f578204,54,55)]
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
theorem conclusion : AffineWireTree.Solves t1108 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1108

namespace W113Vega13.C00.N1109
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1109
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1109.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x2bd4e3e3e6158e6ded1ec,0x1000100121100,[.raw 2 0x1fdf75f 19 0x12c020532052f0220021d02190218020d0a0f]⟩,⟨2,0x9097c22eeccc87d4a1d0e,0x1000100211100,[.raw 2 0x1fdfd5f 27 0x12c0219344b32192f192b012a0129032732230a1d141c1e197d17]⟩,⟨2,0xb7a4d4037a0c1f8cc6226,0x100100111200,[.raw 2 0x37df57f 8 0x12b020131020604]⟩,⟨2,0x67f2ef3dbd49055845696,0x100100121100,[.raw 2 0x37df75f 8 0x12b020130020a04]⟩,⟨2,0x1ffe1b4f97c38aff0f0be,0x1011011020011,[.raw 2 0x1d75ff5 8 0x130020a04012b02]⟩,⟨2,0x4b613738017653734c874,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13102012b020604]⟩,⟨2,0x232a421a662f1775f4184,0x1101021010011,[.raw 2 0x177ddf5 8 0x130020b04013302]⟩,⟨2,0x8596cb3ab20c18b1ff60e,0x10120101100,[.raw 2 0x3ddf75f 8 0x133020130020b04]⟩,⟨2,0xbddd20a2a2efe4565cf54,0x110010000112,[.raw 2 0x35f7fd7 36 0x132023236323502933401e13004bf2c012a0427141f781d141b0a171e1501a01204d81b]⟩,⟨2,0x7d7f939a1a6a2d79e8c46,0x110020000111,[.raw 2 0x35fffd5 21 0x13202193419336430322c322b022803270a1d4b11]⟩,⟨2,0x5036e3608ed9a5edcc2ec,0x1001021010011,[.raw 2 0x1f7ddf5 35 0x1300202933302c532192d02ac2b012a0c280a2702261e1e141c14180a16141005bc1b]⟩,⟨2,0x1299c8deece64bceb2016,0x1001011020011,[.raw 2 0x1f75ff5 32 0x1300219353232322e322c642b02280227012632230a201e1d0a160a0d01961b]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1109.length) := [(0xab1cfae42569c5e2d3f16,2,39),(0x814307a29b760a8ea097e,3,41),(0xba75430724468ffeb403c,6,39),(0x42a9397fed3f5938a4f84,13,13),(0x2496ede3f12aaaa4d1d2,13,40),(0x1960ae3d65767876eaaf30,13,47),(0x9087aa38eb1ca83f4b6a0,14,43),(0x17c01d640082bcddd8d526,14,50),(0x1804a6d06b9b0b244e060,16,50),(0x2fdfbd10f2ed3360fe7ee,16,53),(0xc12da7f67734775288d44,18,47),(0x93063248ac46e1a755344,18,53),(0x474e03952c8693781c218,20,29),(0x1f7c3a4f72409715765f46,20,54),(0x2afa4f714f5cad06a77ac,21,29),(0x15e70d3f130a9dbe838aac,21,36),(0x10d8ff46acf156f7516c8,21,47),(0x407ebbab2feeac0bddb5c,22,47),(0x8da54a14722586f6ac688,23,29),(0x1aa9b1aedb30e7517e3ce,23,51),(0x9557fa213af74721d90a0,23,52),(0xeeaf7dc3f933f6a5a5f60,23,54),(0x661f7c954fad5bd7aab00,25,25),(0x155080c33fb4e52830efc,25,30),(0xebc1686e81764cd72afbc,25,36),(0x4483251f466e60b2dcad6,25,51),(0x1c54b704ee98ff76732934,25,52),(0x51e2b1f3387d095048c54,26,36),(0xc45cbb50e48b6513ce2a0,26,44),(0x774d467dbe1258c1650fe,26,53),(0xab70516839ec4a8a8539c,26,54),(0x5414335b8e911802afed4,27,29),(0xe083bfcc6d7183c758d6,27,39),(0x1e80a15ac84cd061e4ba6,27,44),(0x1284eb3d59eb23f9cbfcc4,27,51),(0x1d683e874268695b6432e,27,53),(0x2efb6b55d2c63eafb61f8,28,29),(0x10a66d68788d0951d14f9c,29,30),(0x9d8405d2a681457d9234,29,38),(0xa6e53a7e80e3c89b3e56,29,40),(0x1574861882ef6cfc00af8,29,41),(0xa4ec1d67f9f4b553e606,29,42),(0x255c9ef6442324646db170,30,44),(0x1167dd690b69710d11ece0,30,48),(0xac77a9e2c6c4752dee230,31,35),(0x12c7cd906d6440ee519fee,31,46),(0x2143dbb8f1a915e08e94c,31,52),(0x83c8b13ca38042b57b8c6,31,53),(0x16fa604c972e11866b60,31,54),(0x4fd80a215a6f422f92b92,32,48),(0x3cb9c098be9d8ecc683d8,33,33),(0x18b099ddd4938b7ea0fb6a,33,43),(0xb7c285c1370323518b7de,33,47),(0x40ac87660dcf3c31dab7c,33,50),(0x197bd44c6cd7e99dfe60b0,33,54),(0x3a04b606fa2c0dcc0cec7e,36,52),(0x36f4893f125ff5efe5a65,38,44),(0x2aa5aaf543eb474ab90e2,38,54),(0x1511e8aa56d41b200eea,39,39),(0x26b60352e1aa75743eb27,39,44),(0x22ffb99dbc7c4d35409e,39,49),(0x43bfbe2702a78df92063d,39,50),(0x33fc2d46c7daaf7230143,39,52),(0x4f3925295ebfee501caa,39,54),(0x1f8f5c77cfb24dfa1de73,40,46),(0x28778d49f44c0c51c02a,40,47),(0xc7d9d35484e7fdf5b39,40,48),(0xbd2c6e964a0205b7f652,40,50),(0x420ff1fb3e3578cb6459,40,52),(0xca957efc026034ca3af6,40,53),(0x629abad2f028a9ff2a7fe,41,44),(0x274d862b11fa6faae1ee6,41,48),(0x7bfcb6ace9bea90d1e24,41,52),(0xa52c1db8329d39269e76,41,53),(0x2e4d643183958bc465124,42,50),(0x28a450cd3ae82f8f90408,42,54),(0x16b6197ec6526a61f5656,43,53),(0x144e51892138d5f93dc57d,47,53),(0x16e7fd976a97e9c5b0afaf,48,52),(0x4cdbe26e15b5c8d3af1ab9,51,51)]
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
theorem conclusion : AffineWireTree.Solves t1109 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1109

namespace W113Vega13.C00.N1112
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1112
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1112.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x73434466af7c,0x100100121100,[.raw 2 0x37df75f 8 0x12b020130020a04]⟩,⟨2,0x51dcecc507c0,0x1000100121100,[.raw 2 0x1fdf75f 19 0x12c020532052f0220021d02190218020d0a0f]⟩,⟨2,0xb5226adc22a0,0x100100110200,[.raw 2 0x37df5ff 16 0x1350132012c060131012f012c020608]⟩,⟨2,0x851520b2d850,0x100100111200,[.raw 2 0x37df57f 8 0x12b020131020604]⟩,⟨2,0x4526af505674,0x100101111200,[.raw 2 0x37dd57f 8 0x12b020604013102]⟩,⟨2,0x314e7c7fc3fc,0x102101111000,[.raw 2 0x37dd57f 10 0x135012f012c06013102]⟩,⟨2,0x9b3a3a9f3eb4,0x110010000112,[.raw 2 0x35f7fd7 21 0x13202053705340530052f0f2c041d021504120f11]⟩,⟨2,0x159d3ff2111c,0x210010000111,[.raw 2 0x3df7fd5 12 0x132020135012f012c020c08]⟩,⟨2,0x2bbc7395d290,0x1210010000111,[.raw 2 0x1df7fd5 12 0x132020c040135012f012c06]⟩,⟨2,0x1b8623c431854,0x1000210101100,[.raw 2 0x1ff775f 22 0x13702012a01290128012701261421461d141a01af11]⟩,⟨2,0x4535e4f2d13c,0x102101110000,[.raw 2 0x37dd5ff 10 0x135020131012f012c06]⟩,⟨2,0x13720f2c3838,0x1000120101100,[.raw 2 0x1fdf75f 19 0x137020532052f0220021d02190218020d0a0f]⟩,⟨2,0x2584c5f3c81c,0x1210010001111,[.raw 2 0x1df7f55 12 0x132012f012c020c08013502]⟩,⟨2,0x1c7fb90803a8,0x110121001100,[.raw 2 0x35ddf5f 10 0x1360206040130022204]⟩,⟨2,0xf6d9f5042bc4,0x1001020110011,[.raw 2 0x1f7f5f5 10 0x1300222040136020604]⟩,⟨2,0x876853e7e378,0x1012010001111,[.raw 2 0x1df7f55 10 0x131012f012c06013502]⟩,⟨2,0x128817c8d670,0x111001210011,[.raw 2 0x357ddf5 34 0x32320129022706f0233c20141e01ce1d281c3c1a141614152813320d04e71b013702]⟩,⟨2,0x19cf7b85d8c,0x111021010011,[.raw 2 0x357ddf5 19 0x532052f0220021d02190218020d0a0f013702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1112.length) := [(0x12134ddced0518,1,9),(0x171c065994fd8,1,18),(0x1457f6afff6ee8,1,29),(0x9e6a2b6745ed4,1,49),(0x3c35fa3b940,2,39),(0x1f35d7576ae40,3,20),(0xbe856015ebf0,6,39),(0x1e66fd55c2c68,9,20),(0x52f5c7dc87400,13,47),(0x164609568b928,14,47),(0x8aad4b7819ae,16,44),(0x3338840af83a0,16,52),(0x1c90e8a359874,18,54),(0x2dcc8c52bd5a0,20,44),(0x574869c1c95c,20,49),(0x17712b649598,20,55),(0xc3ed7c592e68,22,35),(0x2672cec13a786,22,44),(0xf04bb3fc9dc,22,49),(0xab378eb36f20,23,47),(0x40e526b6aaef8,24,35),(0xe273421ca158,25,25),(0x1b536d16daac8,25,29),(0x9b2b196fde248,25,35),(0x5346cccf1044c,25,54),(0x1ac645f198478,26,44),(0x2b2cf8cdce658,28,44),(0x550600a56f98,29,29),(0x138767ea76420,29,48),(0x1cf0329d9a9ac,29,51),(0x7a687487c018c,29,52),(0x7995c118d733c,29,53),(0x4f03e7dc0a0c,29,55),(0x5aa843056d57e,30,44),(0x4311ba3ac078,31,55),(0x24c5c0b267554,33,47),(0xb3125bed1eb4,33,55),(0x16bf1a08250448,34,35),(0xd0b8ddb1551cc,34,48),(0x6c9c4e8f634c0,34,52),(0x1277a1d5633020,34,54),(0x78b141636f184,35,46),(0x1b8615868824e8,35,48),(0x1fa592c405f48,36,48),(0x13c99d9a652380,36,50),(0x4e4b77ed81a,39,39),(0x2a5283665ec2,39,43),(0x478f9f793244,39,44),(0x1bbd5d6bf88c,39,47),(0xf9123e09ed28,39,50),(0x60c8a66b50b0,39,52),(0xc9566c851646,39,55),(0x592ca151b3b5,40,44),(0x3277153aa67e,40,48),(0xbde4f284cd4,40,55),(0xb47a311f3c56,41,44),(0xf1ca9cc1184,41,55),(0x250b7d6d68a,42,47),(0x93ae9caf8ff1e,43,44),(0x996ba7d809bfc,43,54),(0x5fa1109511534,46,50),(0x60156f461b9b,46,52),(0x461c9c85413aa,46,55),(0x71d1c0308438,47,48),(0x236e7b84b31df2,48,55),(0x164d371193ed0,49,49),(0x6319839eb72f2,49,50),(0x1b897a64c82c,50,50),(0x2fcb91429625c,50,52),(0x48d8e9c86fd28,50,54),(0x2512bb983e38d,51,52),(0x750396483b694,52,52),(0x267e6289426ea,52,54),(0x7e028004db4a7,52,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t1112 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1112

namespace W113Vega13.C00.N1113
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1113
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1113.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 22 → CachedRows.Data := ![⟨2,0x8285796d4c37cb8b90,0x110120001110,[.raw 2 0x35dff57 18 0x1360201040135013401320130012c020c0c]⟩,⟨2,0x9428f7028dc9a80d0a,0x1001010121100,[.raw 2 0x1f7775f 16 0x1360130012c022302090a0137022404]⟩,⟨2,0x9be921906e749a654a,0x1000100211100,[.raw 2 0x1fdfd5f 36 0x12c024b357d3404f132322f032916270196230a1e141d01b41c01c8190a161e1305ee1b]⟩,⟨2,0xe14af19533c8c5aec2,0x100100110200,[.raw 2 0x37df5ff 16 0x1350132012c060131012f012c020608]⟩,⟨2,0xec65a2c09d64846fc2,0x100100111200,[.raw 2 0x37df57f 8 0x12b020131020604]⟩,⟨2,0xcd4604a38bc4ad39b2,0x102101110000,[.raw 2 0x37dd5ff 10 0x135020131012f012c06]⟩,⟨2,0x59d8ff7f786411808,0x101101211000,[.raw 2 0x375dd7f 14 0x135012f012c0601310224022306]⟩,⟨2,0x4895582c34d77019c6,0x1201101110000,[.raw 2 0x1f5d5ff 12 0x135020c040132012f012c06]⟩,⟨2,0x126bda30b59b363edfe,0x20110101100,[.raw 2 0x3fd775f 8 0x133020137020c04]⟩,⟨2,0x2405c5135ce4853b614,0x1020110101100,[.raw 2 0x1fd775f 8 0x133020c04013702]⟩,⟨2,0x14d51034e8ad7165604,0x110010000211,[.raw 2 0x35f7ff5 10 0x13202012c0209020606]⟩,⟨2,0x30bf997282049f4638,0x210010000111,[.raw 2 0x3df7fd5 12 0x132020135012f012c020c08]⟩,⟨2,0xe9aa4d599a4586ae5a,0x210010001111,[.raw 2 0x3df7f55 12 0x132012f012c060135020c04]⟩,⟨2,0x92433b52c7d73e2292,0x100100210100,[.raw 2 0x37dfddf 14 0x1350132012c060134020c020106]⟩,⟨2,0x481ad21a3584768190,0x1210010000111,[.raw 2 0x1df7fd5 12 0x132020c040135012f012c06]⟩,⟨2,0x8cdc5772b36c39b39c,0x10120101100,[.raw 2 0x3ddf75f 8 0x133020130020b04]⟩,⟨2,0x95b3ae3724b3e7299c,0x110101021100,[.raw 2 0x35ddf5f 14 0x1370136012c0206080130022204]⟩,⟨2,0x8a646594a6457af45c,0x1001121110000,[.raw 2 0x1f5d5ff 19 0x13501330230012c0125020b0132012f012c06]⟩,⟨2,0x132007165ced981158e,0x110101020011,[.raw 2 0x35ddff5 16 0x13702240401360130012c022302090a]⟩,⟨2,0x3e135e1df4220fe270,0x1012010001111,[.raw 2 0x1df7f55 10 0x131012f012c06013502]⟩,⟨2,0x11403e959cdef337a98,0x1001020110011,[.raw 2 0x1f7f5f5 10 0x1300222040136020604]⟩,⟨2,0x1233ab1ba5a1d8f038,0x1001021110011,[.raw 2 0x1f7d5f5 22 0x12a01290128012701261421141a461901af11013602]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1113.length) := [(0xabceb46efec6af8828,3,38),(0x354512e0db2ea4128e2,13,47),(0xb00cb1128a6eecfbe,14,39),(0xb3338628e85f6f7b50,14,47),(0x5d3822e67cc45c1acc,14,48),(0x15d1986330493003cbe,14,49),(0xa8af7e5cddecd523c2,14,54),(0x2c575b1f436aaf4f104,14,55),(0x4fd3949949e4936348a,16,44),(0x5924651f3d8f36ba270,16,50),(0x1f66c5112246d14564,17,39),(0x1d8b7aa99a97d149612,17,48),(0x6b0e6b15adac91e797e,17,54),(0x6ee86f527e1ae0ed8e,18,48),(0x1098c11631d83dcc188,18,54),(0x5fc085116c43ca5d0e4,18,55),(0xc80d601a4fb27a580,19,39),(0x6e5626ff5b88bf71f82,19,44),(0x10465e8318c76dc70a8,20,43),(0x31c5f1aef8aa382ab70,20,44),(0x439b60ce32d9ae208d2,20,52),(0x90660a09db06a7781c,20,53),(0x35f167461b8a3870ce,21,39),(0x1b502af32b77e7bb62,21,52),(0x350868bbed1ac981802,22,48),(0x2b9b7346b5b91ab64cc,22,54),(0x6a5c4cd99eb6c64d824,23,35),(0x45a88fd48db70caf200,23,44),(0xe1aa286c8c5832a1e04,24,35),(0x2bbc1cfaf00ec6be324,24,53),(0xb9e41b5fb073b392b8,25,25),(0xf89319dba2433f90f0,25,52),(0x2ef47478a8fd8689c0,26,54),(0xa553fe602775a9280c,27,35),(0x41fb58f758ab922e4,27,39),(0x23063317fc9a952b5c,27,52),(0x58a5707a8fde1208d86,28,44),(0x1879c6b8deebe8472c4,28,54),(0x3fdd611df523a6d05b0,29,29),(0x3136b1d4d60164754c0,29,30),(0x1947e383a899e0e2244,29,36),(0x631f8ade5c93c9550,29,39),(0x13f110fd4f25371aed2,29,51),(0x1dc339a43289174aa4c,29,53),(0x20056572f62f0f19c6c,30,44),(0x4a4df6dcc8da2bc0d20,31,35),(0x28153496dbce1eaf1a,31,39),(0x1a42c6fa714ca22b290,31,50),(0x49527322820de0e67f2,31,52),(0x18c672f0e6a7bf77bc,33,39),(0x2102618849ab04a07fc,33,44),(0x1ce340769baf9b4965e,33,54),(0xa8ca12d9051348ccd7,38,44),(0x446efaa6511ea8eb43,38,48),(0x453ac156382aae35d,39,39),(0x3562f01b35c774069,39,42),(0x8f6714db978ffea034,39,44),(0x23d30dfaa130b42c49,40,47),(0x406547c92836d4930,40,55),(0x7db23ac59daef0e1ce,41,44),(0x11e84238d081e35e33,41,47),(0x30297bd8277779f6b6,41,50),(0x6029f52e4787c881ac,41,52),(0x5907bd46cbf5ccd370,42,44),(0x2e949e2db99a695bc1,42,52),(0x3e974285f324264e8af,51,51),(0x49aa27f69dcf76567ca,51,52),(0x513aee9ccaba5f9471d,53,53),(0x343c0041d4b18e5b0f1,54,55)]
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
theorem conclusion : AffineWireTree.Solves t1113 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1113

namespace W113Vega13.C00.N1116
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1116
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1116.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x7c00098a08dbb9e94,0x100100111200,[.raw 2 0x37df57f 27 0x12b020f370a34233123300a2c01270a23042104200215020e3217]⟩,⟨2,0x1465a935e2ecb9350c,0x100100120100,[.raw 2 0x37df7df 16 0x1350132012c060130012f012c020a08]⟩,⟨2,0xea299fdcb4b780190,0x100100110200,[.raw 2 0x37df5ff 31 0x1350132012c060a370f341e311e30232f322c01270a2306210220040e2d17]⟩,⟨2,0x7cfa359f2fdfa9e24,0x1000100211100,[.raw 2 0x1fdfd5f 36 0x12c024b357d3404f132322f032916270196230a1e141d01b41c01c8190a161e1305ee1b]⟩,⟨2,0xaecb56d78ffd5100a,0x1200100110100,[.raw 2 0x1fdf5df 12 0x1350132012c020c08012f02]⟩,⟨2,0x2afccecf1afbe05980,0x1000210101100,[.raw 2 0x1ff775f 22 0x13802012a01290128012701261421461d141a01af11]⟩,⟨2,0x172c1f02253311da2,0x111021010011,[.raw 2 0x357ddf5 19 0x532052f0220021d02190218020d0a0f013802]⟩,⟨2,0x590a0516b2f6f3fac,0x111201010011,[.raw 2 0x357ddf5 22 0x12a01290128012701261421461d141a01af11013802]⟩,⟨2,0xb04790e72b31e8e46,0x1000120101100,[.raw 2 0x1fdf75f 19 0x138020532052f0220021d02190218020d0a0f]⟩,⟨2,0x2622d29fdbca323a,0x1210010001111,[.raw 2 0x1df7f55 12 0x132012f012c020c08013502]⟩,⟨2,0x1787528ea0e9a9e66,0x1010010201111,[.raw 2 0x1df7f55 16 0x13801360132012f012c020a0c013502]⟩,⟨2,0x1170f04d9ea6445174,0x210010001111,[.raw 2 0x3df7f55 12 0x132012f012c060135020c04]⟩,⟨2,0x68c1380824bbf59f2,0x110020000111,[.raw 2 0x35fffd5 27 0x13202233514335530232f0f2e462c02280227061e061806176417]⟩,⟨2,0xc6baa8ce335fa496c,0x1012010000111,[.raw 2 0x1df7fd5 10 0x131020135012f012c06]⟩,⟨2,0x86f877588a14fc9f2,0x1012010001111,[.raw 2 0x1df7f55 10 0x131012f012c06013502]⟩,⟨2,0x487be90ce05206fb2,0x1011010001211,[.raw 2 0x1d77f75 16 0x131012f012c0601350132012c020608]⟩,⟨2,0xb8b20d25b87c0cd00,0x1101001210011,[.raw 2 0x177ddf5 8 0x136020b04013302]⟩,⟨2,0xb9a9ce19bc4484296,0x1001010110012,[.raw 2 0x1f775f7 12 0x1300222040137012f012c06]⟩,⟨2,0x596e53e8a98033cc4,0x1001010111012,[.raw 2 0x1f77577 12 0x130012f012c022208013702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1116.length) := [(0xb310bbdca05976394,1,39),(0x15504bf147127d126,3,38),(0x155cba7928de057ee8,3,39),(0xc883380c9401ffdb8,3,40),(0x313d2d33aa35a29bf4,13,35),(0x5ee166e13ec6a10c6,13,47),(0x49352b098aa1993520,13,50),(0x17fc2f6a0fd028ac84,14,47),(0x1f92c81dd2fd9bf524,15,44),(0x5832074dee1606e760,18,48),(0x2e962ae14285e92238,19,54),(0x37b56e0422621d4bd6,20,50),(0x1180f22d11681c0702,20,51),(0x2254b44d7b05068a44,20,52),(0x2bd8c2c89bf37da1ee,20,54),(0x29264a46288382386e,20,56),(0xdce4d2352b90658f8,22,29),(0x1a4375b17cd9fce466,22,46),(0x12ab1605c50334462a,22,49),(0xcfa7ee49936c206ca,22,54),(0x78081d98d293f1710,23,35),(0x24e3a9964c9e0e3304,23,50),(0x24c597cb286351c6dc,24,35),(0x4537b39339068a0f2c,24,56),(0x1e4c54f9b7b4a91d64,25,35),(0x2d83d5b1d5917c4e22,25,52),(0xcbc5bdd5fce8e1626,25,54),(0x3c735d4b051ddb9672,25,56),(0xdf7e6c8bd629de7b4,26,29),(0x4b520a651a85845d8,26,50),(0xd72306c84fec0dce,26,54),(0x1131ddbc2f89f2ca5c,27,29),(0x5e3fa1b3bf1281cf62,28,44),(0x21c669069dc159adb0,29,29),(0x26a0dbef5e7bafaa6,29,39),(0x11fb742f6fb4a36e3c,29,43),(0x1fc510c456c3b8c29c,29,46),(0x4e5f6fbaa8db7a8c42,29,52),(0x9b021dd75d1fd66b0e,29,53),(0x20c6e2789bbd5953b2,31,50),(0x7e1cba39900000cac,33,47),(0xded2254ce40130c10,33,50),(0x2088e639521a4d622,33,55),(0x4880013b99c8afd748,34,48),(0x128d923b5aeb9a08cc,35,38),(0x54d3935c7970e745c6,35,48),(0x37da881e906fd463a,38,44),(0x3f01bddab56f4ee0,38,50),(0xb9d511d71f192deff,38,56),(0x9148258b340cec2c,39,39),(0x12da312ba9743edcf5,39,43),(0x14a103c102abca298e,39,48),(0xd475bede39a51152d,39,49),(0x2c5e046a4f71b6373,39,51),(0x3d75fa4f8c5bc1108,39,52),(0x3f3aa6009643e1876,39,54),(0xcb43b81093719583f,39,55),(0x11223a93c2ac8396c,39,56),(0x9b63abf943d8872ba,40,47),(0x8f1cd60979a23e9c,40,48),(0xe0f27b29710da7af7,41,44),(0x4d8b21243f3740a6c,41,50),(0x6a51502c8e82aa296,41,52),(0x379168a6b4402389e,41,54),(0x231050c15805d0406,41,56),(0x7736a30e4415f1960,42,44),(0x91e420fa78be78091,42,50),(0x3c616a7fab6d326e5,42,54),(0x194c5024aa2cac3f1d,43,43),(0x2763505139858d15ae,48,52),(0x1dc25fc52c06e9b8ad,51,51),(0x7e67967ccfed2d6331,51,52),(0x4dfb30aade3f6ad73,55,55)]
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
theorem conclusion : AffineWireTree.Solves t1116 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1116

namespace W113Vega13.C00.N1117
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1117
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1117.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0x244e7,0x1020110101100,[.raw 2 0x1fd775f 8 0x133020c04013802]⟩,⟨2,75077,0x10110201100,[.raw 2 0x3dd7f5f 8 0x133020136020b04]⟩,⟨2,6041,0x20110101100,[.raw 2 0x3fd775f 8 0x133020138020c04]⟩,⟨2,5963,0x10120101100,[.raw 2 0x3ddf75f 8 0x133020130020b04]⟩,⟨2,66637,0x1000200111100,[.raw 2 0x1fff55f 12 0x12c0201350131012f022408]⟩,⟨2,43679,0x1000100111200,[.raw 2 0x1fdf57f 29 0x12c0214380a370f34143214300f2b0127041b021a0218040e14022d19]⟩,⟨2,77051,0x1121001010011,[.raw 2 0x177ddf5 8 0x138020c04013302]⟩,⟨2,52665,0x100100111200,[.raw 2 0x37df57f 27 0x12b020f370a34233123300a2c01270a23042104200215020e3217]⟩,⟨2,15079,0x121001010011,[.raw 2 0x377ddf5 8 0x138020133020c04]⟩,⟨2,53869,0x100100121100,[.raw 2 0x37df75f 8 0x12b020130020a04]⟩,⟨2,27975,0x110010000211,[.raw 2 0x35f7ff5 29 0x1320219370f3619343c30192e3c2c0a2b022706210218101146095a19]⟩,⟨2,97168,0x110010000112,[.raw 2 0x35f7fd7 23 0x13202053705360f340f30192c021f041d04140a122313]⟩,⟨2,0x18f2a,0x210010000111,[.raw 2 0x3df7fd5 12 0x132020135012f012c020c08]⟩,⟨2,29733,0x1010010200111,[.raw 2 0x1df7fd5 14 0x13102240223060135012f012c06]⟩,⟨2,1309,0x1010010201111,[.raw 2 0x1df7f55 14 0x131012f012c022402230a013502]⟩,⟨2,35789,0x1000120110100,[.raw 2 0x1fdf5df 17 0x135013302320230032c0125020d012f02]⟩,⟨2,22685,0x100101111200,[.raw 2 0x37dd57f 8 0x12b020604013102]⟩,⟨2,11058,0x110101000102,[.raw 2 0x35ddfdf 12 0x137020130012f012c022208]⟩,⟨2,65397,0x1101001210011,[.raw 2 0x177ddf5 8 0x136020b04013302]⟩,⟨2,26393,0x1001010110012,[.raw 2 0x1f775f7 12 0x1300222040137012f012c06]⟩,⟨2,35538,0x1001010111012,[.raw 2 0x1f77577 12 0x130012f012c022208013702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1117.length) := [(5015,0,0),(9409,0,1),(9419,0,2),(8944,0,3),(9978,0,4),(8229,0,5),(9262,0,6),(8475,0,7),(9296,0,8),(8955,0,9),(8629,0,10),(9193,0,11),(9219,0,12),(5393,1,1),(9290,1,2),(9263,1,3),(9113,1,4),(8954,1,5),(9313,1,6),(8672,1,7),(9207,1,8),(9358,1,9),(8296,1,10),(9338,1,11),(10186,1,12),(0xbd0b0,1,49),(0x231259,1,55),(4191,2,2),(9215,2,3),(9157,2,4),(10308,2,5),(8621,2,6),(9700,2,7),(8557,2,8),(9088,2,9),(9074,2,10),(8836,2,11),(9122,2,12),(4607,3,3),(8954,3,4),(9217,3,5),(9208,3,6),(9211,3,7),(9210,3,8),(9203,3,9),(9203,3,10),(9225,3,11),(9199,3,12),(0x1c2c34,3,37),(0x292ee,3,53),(5114,4,4),(8469,4,5),(9160,4,6),(8689,4,7),(8538,4,8),(8929,4,9),(8655,4,10),(9325,4,11),(9523,4,12),(3972,5,5),(9959,5,6),(8728,5,7),(10218,5,8),(9491,5,9),(9612,5,10),(9480,5,11),(9206,5,12),(4350,6,6),(9583,6,7),(8608,6,8),(9137,6,9),(9161,6,10),(8939,6,11),(9251,6,12),(4558,7,7),(9617,7,8),(9312,7,9),(9582,7,10),(9356,7,11),(8988,7,12),(4932,8,8),(9156,8,9),(9559,8,10),(8433,8,11),(8357,8,12),(4608,9,9),(9152,9,10),(9166,9,11),(9142,9,12),(4882,10,10),(9082,10,11),(8328,10,12),(4618,11,11),(9694,11,12),(0x1018b2,11,44),(5019,12,12),(0x1f657,13,47),(40383,15,47),(0xb3748,16,44),(38511,16,47),(0x3a29d,16,52),(39271,17,47),(9000,20,44),(0x3b0f7,20,47),(2884,23,47),(0x276aa,24,54),(0x197c0,26,47),(0x6cad4,28,44),(0x596e4,28,47),(57437,29,29),(11336,29,39),(0x4863a,29,48),(0x24ace,29,53),(5250,30,47),(0x37a59,33,47),(0xf2c77,34,44),(0x6f332,34,48),(0x247b6a,34,54),(0x1dba3,35,36),(0x6d5a1,35,45),(0x34449a,35,48),(0x25aaf,35,52),(0x31038,36,49),(0xc9f35,36,52),(80803,36,54),(0x4ed88,36,56),(0xa8e36,37,44),(36013,38,44),(3118,39,39),(77649,39,43),(46707,39,48),(27556,39,49),(0x1fa63,39,50),(41051,39,52),(79630,39,54),(6680,39,55),(52461,40,50),(14802,40,52),(10574,40,54),(18453,42,44),(0x8220b,43,46),(80953,43,56),(0x72a52,44,51),(0xb77f0,45,50),(0xe56d1,45,54),(0xbb034,45,56),(0x6cfd6,48,52),(0x8927a,48,54),(87845,48,55),(0x5b5ba,49,50),(0xe344d,50,50),(0xbb953,50,51),(0x4dbf5,50,55),(0xbc196,53,55),(0xce555,53,56),(52859,55,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1894,![31,23,-9,0,40,-28,2,-25,-13,-11,-28,18,20]),(731,![16,32,-3,0,-16,5,-6,-8,40,3,-5,-19,-12]),(692,![13,-6,-1,0,-4,-23,-19,3,-6,18,37,-40,40]),(646,![17,3,-30,0,7,40,-24,18,-22,-6,-4,-15,-5]),(1645,![7,40,4,0,10,-5,2,-10,-21,2,-28,10,35])]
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
end W113Vega13.C00.N1117

namespace W113Vega13.C00.N1118
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1118
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1118.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x447c4,0x1000100121100,[.raw 2 0x1fdf75f 19 0x12c020532052f0220021d02190218020d0a0f]⟩,⟨2,0x19ef8,0x1201101111000,[.raw 2 0x1f5d57f 12 0x135012f012c020c08013202]⟩,⟨2,51531,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13102012b020604]⟩,⟨2,17005,0x1210010000111,[.raw 2 0x1df7fd5 12 0x132020c040135012f012c06]⟩,⟨2,0x189b6,0x210010000111,[.raw 2 0x3df7fd5 12 0x132020135012f012c020c08]⟩,⟨2,3922,0x100100111200,[.raw 2 0x37df57f 8 0x12b020131020604]⟩,⟨2,20316,0x100100121100,[.raw 2 0x37df75f 8 0x12b020130020a04]⟩,⟨2,12382,0x1201101110000,[.raw 2 0x1f5d5ff 12 0x135020c040132012f012c06]⟩,⟨2,0x25b34,0x10120101100,[.raw 2 0x3ddf75f 8 0x133020130020b04]⟩,⟨2,86591,0x1010010200111,[.raw 2 0x1df7fd5 16 0x13601330132020c080135012f012c06]⟩,⟨2,13463,0x1010010201111,[.raw 2 0x1df7f55 31 0xf371e3628344b320530142f462c0127322404210816460c140a461b013502]⟩,⟨2,46065,0x10110201100,[.raw 2 0x3dd7f5f 8 0x133020136020b04]⟩,⟨2,71954,0x1101001210011,[.raw 2 0x177ddf5 8 0x136020b04013302]⟩,⟨2,34813,0x1001001210011,[.raw 2 0x1f7ddf5 35 0x1360202933302c532192d02ac2b012a0c280a2702261e1e141c14180a16141005bc1b]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1118.length) := [(3118,0,0),(7962,0,1),(8347,0,2),(8603,0,3),(7310,0,4),(8970,0,5),(8171,0,6),(9580,0,7),(10327,0,8),(8913,0,9),(10314,0,10),(7625,0,11),(6654,0,12),(0xfcc3b,0,55),(4551,1,1),(8441,1,2),(8391,1,3),(7710,1,4),(9508,1,5),(8759,1,6),(8222,1,7),(9455,1,8),(8569,1,9),(8314,1,10),(8311,1,11),(7456,1,12),(40806,1,39),(4126,2,2),(8369,2,3),(8615,2,4),(8392,2,5),(8646,2,6),(8659,2,7),(8816,2,8),(8297,2,9),(8395,2,10),(8276,2,11),(8139,2,12),(4208,3,3),(8603,3,4),(8435,3,5),(8424,3,6),(8418,3,7),(8402,3,8),(8403,3,9),(8399,3,10),(8434,3,11),(8418,3,12),(0x28342,3,15),(0x145ba2,3,16),(0x29155,3,29),(3945,4,4),(8446,4,5),(7945,4,6),(8598,4,7),(8683,4,8),(9251,4,9),(9904,4,10),(8283,4,11),(8254,4,12),(4382,5,5),(9019,5,6),(8657,5,7),(8753,5,8),(7624,5,9),(7224,5,10),(8429,5,11),(8367,5,12),(4089,6,6),(8261,6,7),(8874,6,8),(8486,6,9),(8669,6,10),(8466,6,11),(7783,6,12),(3459,7,7),(6919,7,8),(9256,7,9),(8110,7,10),(9247,7,11),(9778,7,12),(3318,8,8),(8352,8,9),(6515,8,10),(9502,8,11),(10195,8,12),(3713,9,9),(7851,9,10),(8340,9,11),(8536,9,12),(3515,10,10),(9061,10,11),(10374,10,12),(3876,11,11),(7481,11,12),(3224,12,12),(0x264b79,12,50),(44328,12,54),(0x5f5c5,13,47),(0x357c3,13,55),(0x2c006,14,47),(12852,14,55),(0xaf1eb,16,44),(0x3c257,18,44),(0x19060,18,52),(0x9892f,18,54),(0x3fa04,18,55),(9514,21,44),(0xb57bf,24,44),(0x41956,28,44),(0x32e09,29,35),(0x1f67cd,29,36),(8290,29,40),(0x77a89,29,43),(0x6753e,29,47),(0x49e12,29,48),(0x1aa55,29,50),(0x45868,29,52),(84345,29,55),(0x77a69,30,44),(0x22b9e,33,44),(0xb9c0d,35,45),(0x1cdaa4,35,48),(0x2f8e6,35,55),(0x19a85b,36,43),(0x66c08,36,44),(0x5dd32,36,46),(0x90d6a,36,47),(0x2c592a,36,48),(0x83029,36,49),(0x61c9dc,36,50),(0x2a9ca8,36,52),(1311,39,39),(86123,39,43),(80640,39,48),(26603,39,50),(18514,39,51),(25270,39,52),(10890,39,53),(34173,39,54),(11225,40,44),(16399,40,50),(2566,40,52),(20504,40,55),(0x40482,44,55),(0x18bc1,45,47),(0x12926d,45,52),(0xfa661,46,48),(0x2e524,47,49),(0x59763,47,50),(0x6d82f,48,52),(0x243f1,48,54),(0xe2d08,48,55),(0xae36c,49,50),(0xc6238,49,54),(0x3b97d,49,55),(80352,50,50),(0x26275,50,51),(0x1bc7f7,50,55),(0x688e9,51,51),(92481,52,53),(0x104c0d,52,55),(0x829f2,54,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1367,![39,14,2,0,23,-20,8,-3,-32,-24,-40,14,35]),(533,![2,-40,-4,0,29,-38,-18,10,-22,5,26,-2,18]),(1484,![12,24,18,0,-16,-16,-4,-7,13,12,24,-40,22]),(79,![21,1,7,0,-5,13,0,-40,-33,23,-11,19,31]),(524,![2,-4,-18,0,12,-7,40,12,2,7,-26,-18,23])]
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
theorem conclusion : AffineWireTree.Solves t1118 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1118

namespace W113Vega13.C00.N1122
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1122
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1122.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x9b7ac6d23510dac5273a4,0x1010010000211,[.raw 2 0x1df7ff5 10 0x13502012b0209020606]⟩,⟨2,0xb6e5547c6bf02de761d76,0x110010001120,[.raw 2 0x35f7f5f 19 0x136020534052c0a24041d0219021502120a0f]⟩,⟨2,0x330742577e6bd7b4f4c78,0x110010000211,[.raw 2 0x35f7ff5 10 0x13202012c0209020606]⟩,⟨2,0x1ad77c4529fa664adb3e8,0x110011000211,[.raw 2 0x35f5ff5 10 0x132020604012c020904]⟩,⟨2,0x4c40eef57c5611d4769f6,0x100100121100,[.raw 2 0x37df75f 32 0x12b025f352d3301fa302d2f01c32e042804270221141d021614152a0d02ac19]⟩,⟨2,0x235ee1aa69d69d24e09ce,0x2000100111100,[.raw 2 0x3fdf55f 13 0x12c0201350133012f01250209]⟩,⟨2,0x3fa43830335013076bd2a,0x1000100112100,[.raw 2 0x1fdf5df 6 0x12c02012f02]⟩,⟨2,0xf5b8512bea0cbcaea720,0x1001101111200,[.raw 2 0x1f5d57f 10 0x12c0209020606013202]⟩,⟨2,0x1b623488a3694f4bca3e6,0x1011011000211,[.raw 2 0x1d75ff5 8 0x131020604012b02]⟩,⟨2,0x3235708763023ccec1bf4,0x1101001020011,[.raw 2 0x177dff5 32 0x1330201c8367d3204bf2e022908280526019624461f1e1b018219641804bf17]⟩,⟨2,0x9709ca03a3f6ed71a1a64,0x1001010101120,[.raw 2 0x1f7775f 21 0x1340205360535053314240220041d021c02190f11]⟩,⟨2,0x20edd097a69a2c7d9a7f2,0x110101010021,[.raw 2 0x35dddfd 21 0x5360535053314240220041d021c02190f11013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1122.length) := [(0x60fa436a7a33ceeca854e,0,40),(0xd115231cac7ac002282c,0,41),(0x653ecace1bb8e03bf74e,2,39),(0x7e20886032a2cfbd5a354,6,39),(0x999ef7a7f65192fa963c2,9,39),(0x1a60f9d01f3ac69492398,13,25),(0x4ba6932b6ec279f2c1c2a,13,47),(0x70a534a7283ef85398c48,14,18),(0x3da91d9764baa40455bc,14,39),(0x1c106caa38bcfb2ebc7a2,14,47),(0x35def495c3efbb3efa2d4,15,18),(0x1e03c93c61c4d52ac426e,15,44),(0xb4966e6c48aa891195674,18,50),(0xfe3bd7a07b115cb943d32,18,53),(0x5f38667c175d2f977d392,19,44),(0x9cc27484e30c35d6de23e,19,51),(0x65633ce4407c5aee04a70,20,50),(0x5a5e85196e730c8215348,21,25),(0x6eb3810a049ebd3781854,21,30),(0x26fd5ad7d66875f428ac8,22,22),(0x191d93862fd6d4894e930,22,23),(0x7d56e603708b78ec07bb0,22,25),(0x3dc5442d05795a7a13552,22,47),(0x2132088de41215457f14f0,22,50),(0x93e4820ca4eb0258aa70c,22,54),(0x1b8fe9fe8fbc5ee928014,23,25),(0x6749f653a90d3a8564b4c,23,30),(0x5a7944bab6921f2cd2f2,23,40),(0x511f75b31144051a91948,23,54),(0x5d4eb53c3ab549fde7020,24,25),(0x478dfcf9b19dbce9f498,24,39),(0xffa61b15bb71fc9f7b0f2,24,46),(0x344a980642f942e643350,25,26),(0x88fb0e806bfc96afbedf4,25,27),(0x7a65354a217b2d377c1e0,25,29),(0x3f49fcd488b071ddfe5dc,25,33),(0x606ddf4e94ff40957d12,25,38),(0x1d914b599f014bc62777ce,26,44),(0x8500bf3c3afdaea8ecdfe,26,53),(0x917f2a3428bde3bb44a08,27,29),(0x2a281d59df3406a76ef7dc,27,36),(0x123fb0840162f2d412ee,27,39),(0x3d187e71add677a54664,27,40),(0xb2606d19bb213aa71a394,27,46),(0xb0f172746f4b283ff78cc,27,53),(0xd1823780e3734855fc2a,28,46),(0x302d1101da1e52cb663b0,29,29),(0x976e973ec0dcc091f6b0,29,32),(0x9ee7e6e9c8eb4c002136,29,38),(0xff9f6b0410a1a7d38f38,29,41),(0x13a8379e939a828809d72,29,42),(0x47646c94b1bedc5cc5f5c,30,44),(0x95d8ba2ad2f3903e7d2e2,30,49),(0x16ba51831c74df09458d4,31,33),(0xf7fc01428213d61b832,31,40),(0x1711623d7625f300b812e2,31,53),(0x1398cfd81f5317310b694,32,32),(0x57c28f16766ca1be80e46,32,43),(0x204ec6cec95900803bb94,33,33),(0xee739cf561f5a217e37be,33,43),(0x20c18128da80a847f36b92,33,54),(0x2ab0427a16ac730590a9c,35,39),(0x2504e6e17e25d650be0a2,35,42),(0x3b60d4fb3d1acbabbb7d4,36,38),(0x15ee4478d10a86024df38,38,46),(0x1920b77dc315a0c10b20d,38,47),(0x50fd72558b7d8d2845e05,39,43),(0x11dacf2efa13ccb47f944,39,45),(0x59e05a0e2217979a9ed,39,50),(0x2bba96bfac420d02bc491,39,52),(0x3bf9edd61bfca5379c024,40,46),(0x18228af4461ddff764420,40,47),(0x1620cc0ec1ecb7fddd4a8,40,48),(0x36909f75e304e0b2c3b2a,40,52),(0x1d7a98351c82ac4dd4,40,53),(0x264d2843adf11f82061bf,41,44),(0x192df7b3557a349a6ff50,41,48),(0x1fc713548004fd449ae9c,42,44),(0x5de2ebfb5631dd72ac94,42,46),(0x1c099aea459e19c742409,42,53)]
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
theorem conclusion : AffineWireTree.Solves t1122 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1122

namespace W113Vega13.C00.N1124
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1124
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1124.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x85a14d6a7a9db39cb8,0x110010000112,[.raw 2 0x35f7fd7 10 0x132020136012f012c06]⟩,⟨2,0x4c27dba0bc07484bb8,0x2000100111100,[.raw 2 0x3fdf55f 13 0x12c0201350133012f01250209]⟩,⟨2,0x1240d00c3de321c5c8,0x1000100121100,[.raw 2 0x1fdf75f 19 0x12c020532052f0220021d02190218020d0a0f]⟩,⟨2,0x1b29b1ea9cd9cbd408,0x1000100111200,[.raw 2 0x1fdf57f 10 0x12c0201320209020606]⟩,⟨2,0x8d8fecb843e5e7ab80,0x1010010000211,[.raw 2 0x1df7ff5 10 0x13502012b0209020606]⟩,⟨2,0x1594edb333abbe61b50,0x1010010000112,[.raw 2 0x1df7fd7 10 0x135020136012f012b06]⟩,⟨2,0x48c913a134a787558,0x1001100111200,[.raw 2 0x1f5f57f 10 0x12c0209040132020604]⟩,⟨2,0xfa7a983aaaadaf8f20,0x100100121100,[.raw 2 0x37df75f 29 0x12b0219350a3341300a2f2d2e012801270220061d021604150a0d4b19]⟩,⟨2,0x197b6ab50bc5aed0fa0,0x110210001110,[.raw 2 0x35f7f57 6 0x13702013602]⟩,⟨2,0x932c22989fbd34d320,0x1101001020011,[.raw 2 0x177dff5 8 0x13302012e020704]⟩,⟨2,0x74f63e265e6da506b8,0x1001011020011,[.raw 2 0x1f75ff5 25 0x130026433643201c82e642b0128012703261e1c1e10029313]⟩,⟨2,0x22065772d011b63d38,0x1001201110001,[.raw 2 0x1f7d5fd 6 0x13602013702]⟩,⟨2,0x111fae961ead94a98,0x1000100110102,[.raw 2 0x1fdf5df 10 0x1360132012c06012f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1124.length) := [(0x82bbe4849853ec2758,3,40),(0x6a99f07b3b75145278,6,39),(0x3cb325a08aa93317eae,13,52),(0x56a3569e83b1ba40e0,16,29),(0x177c2b6ffbe9b082b8,16,52),(0x614e52a574c263ad10,17,29),(0x802b2cf72988948960,18,29),(0x60d0f552d007000ea0,18,34),(0x72dcd983c6bf3c53bc8,18,44),(0xe53616fb79fb0f4d0,19,29),(0x764226225eed63e866,19,52),(0x1b94d9ca2a58a37e868,19,53),(0x308b599abcddea2aa0,22,29),(0x44fd1d2279f26e4360,22,34),(0x1c763307ce9e38d3118,23,47),(0x1158f9d52c0c82c14a0,24,36),(0x3e7a66c2d7a4c8c90f0,24,44),(0x5675896972aa6ed7dd0,24,46),(0x215af9d8e9008e90800,24,47),(0x678298d879c4cfeda8,24,52),(0x1158f9d52c0c82c14a0,25,35),(0x8fa61506b6f54d018,25,40),(0xa0c537b0aaea4a518,25,46),(0x25d231d1b456a6def38,25,48),(0x2c3ec393586c22a6b0,25,53),(0x11f795c4db39e2b5ee0,26,35),(0x1309eb78388e8876348,26,47),(0x17857d620a1a6945b0,26,52),(0x321677aa8701d61e978,26,53),(0x127d7313fbe68009b0,27,39),(0x830a4b005ae008d310,27,46),(0x28228bf596bde2e148,27,47),(0x2a766974461227d0310,27,53),(0xfb4a5bdef44923dd40,28,29),(0xe3a27e2db0ea121ad8,28,47),(0xf71f9cb926fd50fd20,29,32),(0xc305d9a2e71b057f0,29,39),(0x1858b8bb3cd7d42540,29,41),(0x1fcf2b69f1e430e78d0,29,51),(0x4e59a67f9934945e710,30,46),(0xba9b02ceb992a662d8,30,47),(0x2d44b417e61a898fa8,30,51),(0x2c27f87bbd52599e30,30,53),(0x2085543af10ab4a278,31,39),(0x66d25fc5bed9034db8,31,46),(0x1b7c069d7e038fa3100,31,51),(0xbd4180591472c7d800,31,55),(0x64e2c7760b9f9b8388,32,47),(0x14d27c76df97f6c6f00,32,53),(0x5457a0cfbad26e0fd80,33,35),(0x361154be953db09190,33,51),(0x3f977b2d9ebacb5b00,33,53),(0x29287e711b564eab530,33,55),(0x244e4880e166cfe0cb0,34,54),(0x43d1ff6816d3e871bd8,35,50),(0x2fbe8dfab9d6c60230,36,40),(0x1762dde09c2c1ad014,38,46),(0xcdb9b385c487e07d94,39,43),(0x107880a710ac185a20,39,48),(0x1c60d603146811d348,39,50),(0xb3e7609fee9844f3a4,39,52),(0x25e36fad181c30690c,40,46),(0x4be845dcea1832d710,40,47),(0x269de936a4d37b0c1c,40,54),(0x25f58221c02f2510e4,41,47),(0x20cf21e214954a66b1,41,52),(0xc5b66694362d4b444,42,47),(0x24005c7f370db8ce34,42,53),(0x6366874c142e0f9bf48,43,51),(0x33dbae039f55c92b550,43,53),(0xd03aba5b0f6a1854f8,43,55),(0xfc8bbbe4d1f2e94add0,44,50),(0xc942baf9c4dda5211c,45,47),(0x4736cd6c2c04b27da74,46,50),(0x594951807f24c376648,47,50),(0x11f6b782578ac24a5678,48,55),(0xc6017433f59049e31cc,50,55),(0x15694730f505524bb0c,51,51),(0x923064b41ef8627535,51,52)]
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
theorem conclusion : AffineWireTree.Solves t1124 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1124

namespace W113Vega13.C00.N1125
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1125
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1125.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x4a3c19a80dfb14f265ea2,0x1000100121100,[.raw 2 0x1fdf75f 19 0x12c020532052f0220021d02190218020d0a0f]⟩,⟨2,0x1eb4fba12cc11ed64e8e2,0x1001010201110,[.raw 2 0x1f77f57 28 0x134020196377d320329022801fa24322232200a1e141d1e1c01fa15]⟩,⟨2,0xb2a76427f21756e2289a,0x200100111100,[.raw 2 0x3fdf55f 30 0x12b02193701c83501c8337d321930642f0c280d27281d1e191e0e03f417]⟩,⟨2,0x392ba0739b5521650c176,0x1101001020011,[.raw 2 0x177dff5 8 0x13302012e020704]⟩,⟨2,0x38f081d94bc5d478a806,0x100100121100,[.raw 2 0x37df75f 37 0x12b0201e13704f1350def3001e12f09b02e17282027462101a01d4616461503860d10ff19]⟩,⟨2,0x191b214c6ee15c956f1ec,0x1001011020011,[.raw 2 0x1f75ff5 25 0x130026433643201c82e642b0128012703261e1c1e10029313]⟩,⟨2,0x25c27f2a5e0805871016,0x110110000112,[.raw 2 0x35d7fd7 25 0x1432052d1424021d021b02180214021319110137012f012c06]⟩,⟨2,0xd0fea61772c97f039636,0x110110001112,[.raw 2 0x35d7f57 25 0x5340532052f0a2d052c0a24021f041d021a02101415013702]⟩,⟨2,0x1840c2ce4a31c357cd52a,0x110110200110,[.raw 2 0x35d7fd7 29 0x19320a2e0a2b0127052514240a22041d0619021819150137012f012c06]⟩,⟨2,0x13cbdb3db07b69862b2,0x1011011200011,[.raw 2 0x1d75ff5 28 0x7d377d35322f0228032732221e1e141d0a1c1e19141401af17012b02]⟩,⟨2,0x1183d6a1244c1b8cba6e2,0x1010010000112,[.raw 2 0x1df7fd7 35 0x13502029337643401e12f192d03c22b032a02273222321f641d1e1c5a17281204a61b]⟩,⟨2,0x1cc66263b6c4e91dae468,0x1010010000211,[.raw 2 0x1df7ff5 25 0x1350205370534052f0a2b0220021d021b021802110a060f15]⟩,⟨2,0x1e12495cd5530dae325fe,0x110010000112,[.raw 2 0x35f7fd7 21 0x132020a37052f0a2c021f021d0217021402120f11]⟩,⟨2,0x11c055cb8bf0368e40dec,0x1001001210001,[.raw 2 0x1f7ddfd 29 0x137020f320a2f052e0f2b0a22081e041d021902180217041408102d19]⟩,⟨2,0x143c89b7d1ea5aed75a80,0x2010010000111,[.raw 2 0x3df7fd5 23 0x13502193719331930192f322c322b022803270a1d4b13]⟩,⟨2,0xe3416734608e602f3c84,0x110101210001,[.raw 2 0x35dddfd 28 0x196377d320329022801fa24322232200a1e141d1e1c01fa15013402]⟩,⟨2,0x1f1893602f187609ba53a,0x1000110201110,[.raw 2 0x1fd7f57 31 0x1340224047d376432192f192e192b012801270326019623281d141c01af17]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1125.length) := [(0x5fcc6a387ba25bbcfe678,13,47),(0xe5d2fbb3236cd93d78e6,13,50),(0x7c8c812daaefc44d783b6,13,52),(0x314c8a9b0f4eeffa697d0,14,36),(0x500f4cb83158d95a2b30,14,46),(0xaa591885dff447d3b75c,15,53),(0x2a59a9b5d48f95fa95e70,16,43),(0x2b774546d74355b95b970,16,44),(0x79930038c08b7ff456224,16,50),(0x776a29e805ff911f81462,16,51),(0x1b3cee693487ea2712c8c,16,52),(0x1d571ef45fa142d91ac6c,17,36),(0x279d19ef80c5fc175fd0c,18,43),(0x25c66f005e444fa6adea,21,47),(0x9478e5045885f676bfa8,22,36),(0x2bdbe4c9e21cfb142b3da,22,53),(0xad3af62cf239e706f5e86,23,47),(0x2b533b1aed43e6067afe8,24,25),(0x57a8790059d5dd07fefa,24,39),(0x433d9d2f18815fcb34dc,24,40),(0x4a9fe92c63fa8ac19752c,24,46),(0x6a1160a6c7ba78859d78,25,25),(0x28121b3d7c44e0fb4a44,25,29),(0x1de91540becc11ca192a8,25,48),(0x31440883179d2d39a11a0,25,52),(0x9d404ee8d0952790e137e,26,44),(0x8a714f57f58066ae60d5a,26,53),(0x31143546fc8e62cf8e16,27,39),(0x549206f66dd881b69e43c,27,46),(0x1945002cd7cabf8f847ac,27,53),(0x66081c270c2bedbdbcd9c,28,36),(0x8de7c93a9d8d816518ac,29,29),(0x5f1fb8c4cb6df6b3af48,29,39),(0x55895a410715e6c0e89c,29,41),(0x7369f7b211298e5b14ae,29,48),(0xfacbca3360b5672f1330,30,53),(0x5e870188fc5dc5ee3e142,30,55),(0x6e5f4bae2eb160aa35a4,31,32),(0x371b3a2d213a8aab6de2,31,39),(0x4cb163fa2ca05679ffc,31,46),(0x4c6e5463113a8d66de02e,31,47),(0x175d54a21d752f7659cec,32,32),(0x1056253df88b12df3e3f2,32,50),(0x2218b41887586d666f2c4,33,43),(0x11529292c2701eba49f22,33,47),(0x6e76745560c170a8281ec,33,50),(0x8aa6a93896197c4bf1f6,35,38),(0x1a894f9837d7b4c6d9c90,36,38),(0xafa0e691a6a829f80b60,36,42),(0xeea84befdbcf9ea0dcb5,38,46),(0x33723dc89b832c0bc5f6,38,47),(0x356102517fc2686f643,39,39),(0x9587f30844705fffec81,39,43),(0x9f7e490449c058fa5d16,39,46),(0xbc1f781a47f267d5c4a,39,47),(0x14d781376d8d2c5235ce6,39,50),(0x1a931ae76b11254fb38df,39,52),(0x78c5f895f76a887320d,40,40),(0x241f6bb178003879cca3,40,45),(0x17191f255ef4fb12b0439,40,46),(0x391591d4f7e7fce04ad4,40,47),(0x132627c35a1c8f4621f91,40,50),(0x13e51a674c6310ce34068,40,55),(0xffd6ce4ff838eacb5d61,41,47),(0x3ee2111fd503a9eb653f,41,48),(0xa8bf2abfdae4101cc088,41,50),(0x2f7a44373708bad6816a,41,51),(0x36fd477b13f762bc5593,41,52),(0x76440e2604fe75c7cccc,41,55),(0xb73e0b050bb3acbc60c6,42,46),(0x4553549c4b0cbe25f8fb,42,55),(0x4e5d78252c38b8ce7195,43,44),(0xf63d069b2b4b602ec37dc,45,46),(0xe4a8770847cf3f45b7207,50,53),(0x2d3db0decbd80d52702b2,51,51)]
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
theorem conclusion : AffineWireTree.Solves t1125 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1125

namespace W113Vega13.C00.N1127
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1127
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1127.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x1ec91,0x1000100121100,[.raw 2 0x1fdf75f 19 0x12c020532052f0220021d02190218020d0a0f]⟩,⟨2,28420,0x111011020011,[.raw 2 0x3575ff5 19 0x532052f0220021d02190218020d0a0f012c02]⟩,⟨2,25385,0x100100121100,[.raw 2 0x37df75f 8 0x12b020130020a04]⟩,⟨2,69825,0x110101010201,[.raw 2 0x35dddfd 28 0x1c83619323230192d322c01290428322414201e1d3c187d17013402]⟩,⟨2,0x20a75,0x1001010201110,[.raw 2 0x1f77f57 34 0x1340201fa36193201962e192c01962b022a0d28322501c8243222321d501902c519]⟩,⟨2,0x352d4,0x1101001020011,[.raw 2 0x177dff5 8 0x13302012e020704]⟩,⟨2,54693,0x1001010101210,[.raw 2 0x1f77777 28 0x1340201c83619323230192d322c01290428322414201e1d3c187d17]⟩,⟨2,856,0x110101210001,[.raw 2 0x35dddfd 34 0x1fa36193201962e192c01962b022a0d28322501c8243222321d501902c519013402]⟩,⟨2,0x1d23b,0x110100121100,[.raw 2 0x35df75f 25 0x6433643201c82e642b0128012703261e1c1e10029313013002]⟩,⟨2,0x22c32,0x210010000111,[.raw 2 0x3df7fd5 20 0x1320264351933642c012804271e121e0d01c80f]⟩,⟨2,76063,0x110010000211,[.raw 2 0x35f7ff5 28 0x132027d360196357d3164304b2e01962c042701262817141101c815]⟩,⟨2,5360,0x1210010000111,[.raw 2 0x1df7fd5 8 0x132020c04013502]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1127.length) := [(9775,0,0),(21193,0,1),(21855,0,2),(20274,0,3),(19381,0,4),(20818,0,5),(21213,0,6),(20986,0,7),(20948,0,8),(20899,0,9),(20254,0,10),(20510,0,11),(20500,0,12),(9533,1,1),(20274,1,2),(20675,1,3),(21792,1,4),(20586,1,5),(21512,1,6),(20988,1,7),(20343,1,8),(20316,1,9),(20397,1,10),(20193,1,11),(19268,1,12),(9745,2,2),(20503,2,3),(21546,2,4),(20552,2,5),(19916,2,6),(20076,2,7),(20435,2,8),(20398,2,9),(21033,2,10),(20897,2,11),(20986,2,12),(0x98f35,2,36),(10453,3,3),(20339,3,4),(20716,3,5),(20579,3,6),(20712,3,7),(20707,3,8),(20746,3,9),(20854,3,10),(20776,3,11),(20864,3,12),(0x5bcd2,3,44),(0x9fe56,3,50),(9312,4,4),(20975,4,5),(20734,4,6),(20945,4,7),(21146,4,8),(21091,4,9),(20811,4,10),(21025,4,11),(21341,4,12),(10229,5,5),(20479,5,6),(20520,5,7),(20478,5,8),(20489,5,9),(20511,5,10),(20465,5,11),(20498,5,12),(9625,6,6),(19909,6,7),(20591,6,8),(20588,6,9),(21035,6,10),(21069,6,11),(21875,6,12),(26561,6,40),(9958,7,7),(20578,7,8),(20575,7,9),(20819,7,10),(20911,7,11),(21324,7,12),(18435,7,40),(10230,8,8),(20506,8,9),(20526,8,10),(20472,8,11),(20394,8,12),(10242,9,9),(20543,9,10),(20505,9,11),(20419,9,12),(10116,10,10),(20246,10,11),(20023,10,12),(10093,11,11),(19893,11,12),(9484,12,12),(66493,13,23),(0x2d59d,13,44),(35354,13,45),(0x59f13,13,54),(6266,16,44),(34951,16,54),(0x111c4e,17,36),(43626,20,29),(4293,20,49),(12286,23,25),(14123,23,29),(0xbe79d,23,35),(3042,23,39),(4400,23,40),(0x728cb,24,36),(0xd79e9,24,46),(87138,25,29),(9535,25,39),(0x331e8,26,36),(0x25b94,28,36),(4887,29,29),(0x78998,29,36),(12689,29,39),(78319,29,48),(2552,30,40),(517,31,40),(56471,33,36),(0x20e939,34,48),(0x12b84c,35,44),(0x20898c,35,45),(0x1a092f,35,54),(20537,36,38),(0x40cfcc,36,45),(0xb6e9b,36,47),(0x369cba,36,48),(0x9394c,36,53),(0x3563e0,36,54),(0x83c9a,37,46),(0x2de29,37,47),(6936,38,47),(713,39,42),(34833,39,45),(69015,39,46),(8815,39,49),(70946,39,52),(49094,39,54),(26354,40,45),(0x1eb90,40,46),(22179,40,47),(4590,40,53),(17019,40,54),(0x1414fc,43,54),(0xa9c7f,44,44),(0xab3dc,44,46),(0x83b43,44,50),(0x99091,44,52),(0x1499c8,45,46),(0xb2d37,45,47),(0x3307e,45,50),(0x39dea,46,51),(0x7e92a,46,53),(0x2f35af,46,54),(0xe0ae2,47,48),(0x56db3,47,49),(0xe4b69,47,51),(0xc2070,47,54),(0x2f071,48,53),(0x75407,50,54),(0x76712,53,53),(0x2cb75,53,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(783,![14,27,-19,-4,-5,0,-36,-21,2,2,15,17,40]),(40295,![1,2,-2,-3,-1,4,1,-1,1,1,0,-3,-1]),(3247,![7,0,-1,-4,-12,1,-20,40,-1,-1,4,-10,1]),(740,![40,-33,-32,-7,29,-2,2,0,-5,-5,11,4,-8])]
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
theorem conclusion : AffineWireTree.Solves t1127 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1127

namespace W113Vega13.C00.N1130
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1130
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1130.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,83111,0x100100121100,[.raw 2 0x37df75f 8 0x12b020130020a04]⟩,⟨2,89115,0x110100121100,[.raw 2 0x35df75f 25 0x6433643201c82e642b0128012703261e1c1e10029313013002]⟩,⟨2,10574,0x100101111200,[.raw 2 0x37dd57f 8 0x12b020604013102]⟩,⟨2,0x28055,0x210010000111,[.raw 2 0x3df7fd5 22 0x132024b3619356433192c012804271e201e1201c811]⟩,⟨2,42206,0x1210010000111,[.raw 2 0x1df7fd5 8 0x132020c04013502]⟩,⟨2,0x1a129,0x110020000111,[.raw 2 0x35fffd5 8 0x132020136020604]⟩,⟨2,0x22cc4,0x110101001120,[.raw 2 0x35ddf5f 21 0x138020a3605330a32052c0a22021d061902161411]⟩,⟨2,76460,0x102101111000,[.raw 2 0x37dd57f 6 0x13502013102]⟩,⟨2,33272,0x110100101120,[.raw 2 0x35df75f 8 0x138022204013002]⟩,⟨2,0x319b0,0x1101001020011,[.raw 2 0x177dff5 8 0x13302012e020704]⟩,⟨2,48828,0x1001010110021,[.raw 2 0x1f775fd 21 0xa3605330a32052c0a22021d061902161411013802]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1130.length) := [(2539,0,0),(4718,0,1),(4852,0,2),(5124,0,3),(5124,0,4),(5241,0,5),(4840,0,6),(5327,0,7),(5068,0,8),(4793,0,9),(5198,0,10),(4990,0,11),(4886,0,12),(2884,1,1),(5341,1,2),(4999,1,3),(4708,1,4),(5308,1,5),(5306,1,6),(4376,1,7),(4744,1,8),(5467,1,9),(5096,1,10),(5036,1,11),(4851,1,12),(2567,2,2),(5008,2,3),(4786,2,4),(4453,2,5),(5391,2,6),(4955,2,7),(5359,2,8),(4935,2,9),(4669,2,10),(5423,2,11),(5422,2,12),(2504,3,3),(5066,3,4),(4969,3,5),(5043,3,6),(5071,3,7),(5027,3,8),(5051,3,9),(5019,3,10),(5013,3,11),(5080,3,12),(0x38273,3,44),(2560,4,4),(4497,4,5),(5086,4,6),(5407,4,7),(5470,4,8),(4537,4,9),(4780,4,10),(5384,4,11),(5326,4,12),(2120,5,5),(6057,5,6),(5568,5,7),(6096,5,8),(4026,5,9),(4096,5,10),(5864,5,11),(5793,5,12),(2323,6,6),(4432,6,7),(4204,6,8),(5811,6,9),(5682,6,10),(4408,6,11),(4367,6,12),(0xdba1d,6,29),(0x6717d,6,34),(0xe041d,6,50),(2742,7,7),(4704,7,8),(5112,7,9),(5468,7,10),(4496,7,11),(4745,7,12),(2013,8,8),(5895,8,9),(5946,8,10),(4148,8,11),(4277,8,12),(2305,9,9),(4303,9,10),(5845,9,11),(5785,9,12),(2147,10,10),(5690,10,11),(5743,10,12),(2158,11,11),(4393,11,12),(0x8123a,11,56),(2249,12,12),(0x6fe96,14,46),(0x64705,14,50),(0x22ac2,14,54),(4337,16,29),(72724,18,29),(7215,19,56),(0x5e204,20,35),(4684,21,39),(0x8638d,21,54),(0x1e79c,22,29),(2373,23,39),(0x1a602,25,29),(4738,25,39),(0x1ea75,27,56),(42431,28,46),(42876,29,33),(0x22140,29,35),(16244,29,40),(0x8309e,29,44),(0x2550c,29,47),(0x6230c,29,51),(0x29f43,29,56),(44957,32,46),(0x2690a,33,50),(0x1416a2,34,48),(52498,34,51),(0x14d1b2,34,55),(0x17905a,35,36),(0xed4e9,35,45),(0xbf515,35,46),(0x1f4ab2,35,52),(60468,36,39),(51692,36,40),(38720,36,42),(0x4baa9,36,47),(0x45f13,36,50),(0x4243d,36,53),(0x14d8be,37,46),(0x64b7f,37,47),(0x34703,37,56),(51211,39,46),(63391,39,49),(29334,39,55),(70335,39,56),(19068,40,46),(8019,40,47),(45885,40,52),(17388,40,54),(44987,40,55),(0xdada9,44,44),(0x672dd,44,50),(0xd1c9e,44,51),(0xefeec,44,52),(0x44921,45,46),(0xa7fdf,45,56),(0x1294e3,46,46),(25518,46,50),(0x189256,46,55),(0x5be9f,47,56),(0xaa5a5,49,50),(0x1397a2,49,54),(0xa8130,50,50),(0x127822,50,51),(0xb326e,50,55),(40754,50,56),(0x4b039,51,56),(77050,52,56),(0x1c3224,54,55),(0x138317,54,56),(0x256daf,55,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(72621,![4,2,-2,4,0,-1,-1,-2,-1,-1,2,0,4]),(197,![16,15,-23,-2,-16,40,22,5,-1,-20,-3,-3,-15]),(59198,![1,-1,0,2,2,0,-1,-2,-2,-1,-4,4,-2]),(232,![3,7,-14,-1,-15,-40,30,16,38,-32,-33,31,30]),(2161,![22,-40,-16,2,19,2,-18,34,4,-18,3,-10,2])]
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
theorem conclusion : AffineWireTree.Solves t1130 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1130

namespace W113Vega13.C00.N1132
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1132
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1132.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,17952,0x100100111200,[.raw 2 0x37df57f 8 0x12b020131020604]⟩,⟨2,32261,0x1001010100210,[.raw 2 0x1f777f7 12 0x139020133012e012d020608]⟩,⟨2,0x3df0e,0x1001010100120,[.raw 2 0x1f777df 12 0x139020133012f012e022408]⟩,⟨2,0x1a501,0x100100121100,[.raw 2 0x37df75f 8 0x12b020130020a04]⟩,⟨2,0x229e0,0x1000100121100,[.raw 2 0x1fdf75f 19 0x12c020532052f0220021d02190218020d0a0f]⟩,⟨2,18371,0x1201101111000,[.raw 2 0x1f5d57f 20 0x64351933642c012804271e121e0d01c80f013202]⟩,⟨2,2834,0x1001101111200,[.raw 2 0x1f5d57f 10 0x12c0209020606013202]⟩,⟨2,63666,0x110100121100,[.raw 2 0x35df75f 25 0x6433643201c82e642b0128012703261e1c1e10029313013002]⟩,⟨2,3865,0x1000100112100,[.raw 2 0x1fdf5df 6 0x12c02012f02]⟩,⟨2,0x24544,0x1101001010021,[.raw 2 0x177ddfd 12 0x133020139012f012e022408]⟩,⟨2,0x2bdf2,0x210010000111,[.raw 2 0x3df7fd5 20 0x1320264351933642c012804271e121e0d01c80f]⟩,⟨2,29270,0x110020000111,[.raw 2 0x35fffd5 8 0x132020136020604]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1132.length) := [(10096,0,0),(17735,0,1),(17832,0,2),(17012,0,3),(17926,0,4),(19441,0,5),(17564,0,6),(19025,0,7),(17892,0,8),(17926,0,9),(19058,0,10),(17387,0,11),(18895,0,12),(9554,1,1),(18285,1,2),(19051,1,3),(17803,1,4),(18316,1,5),(18151,1,6),(17934,1,7),(18814,1,8),(18714,1,9),(18147,1,10),(17976,1,11),(18062,1,12),(9623,2,2),(18962,2,3),(18067,2,4),(18117,2,5),(18263,2,6),(18610,2,7),(17397,2,8),(17296,2,9),(18747,2,10),(18636,2,11),(18522,2,12),(9555,3,3),(17265,3,4),(18247,3,5),(18539,3,6),(18362,3,7),(18403,3,8),(18440,3,9),(18469,3,10),(18518,3,11),(18320,3,12),(31172,3,40),(0x30ffb9,3,48),(0x12bd86,3,49),(0x58c86,3,50),(0xa1005,3,51),(0x1f1f38,3,55),(9259,4,4),(17628,4,5),(18936,4,6),(18048,4,7),(18795,4,8),(18825,4,9),(18210,4,10),(19407,4,11),(18698,4,12),(9852,5,5),(17566,5,6),(19009,5,7),(17849,5,8),(17858,5,9),(18536,5,10),(16825,5,11),(18005,5,12),(9442,6,6),(17800,6,7),(18543,6,8),(18576,6,9),(17428,6,10),(18905,6,11),(17678,6,12),(0xb4fad,6,34),(0x450cb9,6,35),(0x3ca496,6,36),(0x6f4dc,6,46),(9531,7,7),(17259,7,8),(17288,7,9),(18894,7,10),(17679,7,11),(18524,7,12),(9814,8,8),(19669,8,9),(17015,8,10),(18038,8,11),(17237,8,12),(9833,9,9),(17039,9,10),(18090,9,11),(17294,9,12),(9849,10,10),(17859,10,11),(19406,10,12),(9805,11,11),(18233,11,12),(9646,12,12),(0x106b12,12,46),(0x5d10c,12,50),(0xa00a5,13,44),(0x4bb1a,13,47),(0x37ce9,13,51),(42306,14,44),(0x23e7e,14,47),(0x382bd,18,46),(12617,21,39),(0x33933,21,54),(72472,21,57),(14416,22,39),(3947,22,40),(0x2a2bb,22,44),(10287,22,48),(8409,22,57),(0xa2eaa,23,35),(0x28669,23,36),(6770,23,39),(0x3dc8f,23,57),(0x9c139,24,36),(74296,25,56),(0x6cb97,27,36),(0x6c629,28,44),(27757,29,32),(19348,29,40),(0x7244c,29,47),(0x4aeb3,29,48),(0x43325,31,36),(49629,33,44),(0xefbb4,34,48),(45899,35,39),(0x2536f2,35,44),(0x23f538,35,45),(0x53193,35,46),(0x172346,35,49),(0x18acf3,35,57),(68043,36,38),(56331,36,39),(0x15404e,36,45),(83483,36,47),(0x26ecad,36,48),(0x2cdd63,36,49),(0x282ced,36,55),(265,39,42),(6692,39,45),(59837,39,46),(50421,39,55),(11814,39,57),(13403,40,46),(58920,40,47),(14348,40,48),(2667,40,49),(26756,40,52),(26877,44,51),(0x13c4b3,44,55),(0xbf60c,45,46),(0x10e366,45,47),(0xf07e6,47,48),(0xa342d,49,54),(0x40e09,49,56),(0xdd8fe,50,50),(80453,51,51),(0x2b6be,56,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(27380,![2,1,-2,0,-2,4,-1,0,2,2,-1,-4,-2]),(367,![17,15,-20,-2,-24,36,-12,3,23,23,-11,-40,-18]),(438,![6,28,-17,1,8,-24,-26,-25,16,16,32,-8,40]),(195,![29,-8,16,-2,-19,28,-23,31,-38,-38,40,-20,27]),(2144,![34,-35,-31,-31,40,0,-5,-3,-1,-1,-7,-4,2])]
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
theorem conclusion : AffineWireTree.Solves t1132 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1132

namespace W113Vega13.C00.N1133
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1133
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1133.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x5b78c1e73308c5dae7a,0x1001010102110,[.raw 2 0x1f777d7 6 0x13402013902]⟩,⟨2,0xf5d6ab9adba60a1abe,0x100100111200,[.raw 2 0x37df57f 8 0x12b020131020604]⟩,⟨2,0x3b7adbad28d1097893c,0x110101012001,[.raw 2 0x35dddfd 6 0x13902013402]⟩,⟨2,0x32a1ab0d93c947487a2,0x1000100121100,[.raw 2 0x1fdf75f 19 0x12c020532052f0220021d02190218020d0a0f]⟩,⟨2,0x1dc337508ea8eb01906,0x1000100111200,[.raw 2 0x1fdf57f 10 0x12c0201320209020606]⟩,⟨2,0xcbbda848a128782,0x1210010000111,[.raw 2 0x1df7fd5 8 0x132020c04013502]⟩,⟨2,0x3ff42c02d85c12f90f2,0x210010000111,[.raw 2 0x3df7fd5 20 0x1320264351933642c012804271e121e0d01c80f]⟩,⟨2,0xfe3aabee8740657840,0x110010000211,[.raw 2 0x35f7ff5 10 0x13202012c0209020606]⟩,⟨2,0x591d1c99189a9c65a6,0x110020000111,[.raw 2 0x35fffd5 8 0x132020136020604]⟩,⟨2,0x162511830fdbd107602,0x1101001020011,[.raw 2 0x177dff5 8 0x13302012e020704]⟩,⟨2,0x30cbdcc9f065480afdc,0x110100121100,[.raw 2 0x35df75f 25 0x6433643201c82e642b0128012703261e1c1e10029313013002]⟩,⟨2,0x66353e46b793a211b8,0x1011011020011,[.raw 2 0x1d75ff5 8 0x130020a04012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1133.length) := [(0x1359f18ae5548d48b2a4,3,44),(0x11cad61a0c499bfaefc,13,36),(0xe3554f34f5b1579ba8,13,47),(0x1279448a07ef607b0974,13,52),(0x122bc678e719cb785b10,14,35),(0x691ae44bcdf5271c130,14,36),(0xb917fd9d500ccff1ec,14,39),(0x133de2d50b1327a37bf6,14,57),(0x7737b8aeedb90c41234,16,44),(0x2f371e68be6c2be363c,16,49),(0xd80a4ef8c1f5d8839e,16,52),(0x49cf73d8da7dde97cf6,16,55),(0x6cf363f09f696ab91a4,18,46),(0x48832a628071aa16158,18,57),(0x5133ec1f0f19d7964b6,20,50),(0xeb41dcd4e2944de934c,21,35),(0x5235db6063b6c663de,21,39),(0x79a7ce0b22b77ebcc,21,40),(0x583ef61b1fadbbbf0,23,25),(0x4bfa8a65f9d56c56118,23,35),(0x36e66ef455af4782c18,23,36),(0x38f677005a7718ebc86,23,46),(0x376f1119d29f8935bc,25,29),(0xc0e0ae653bbbe149dac,25,36),(0x4b053a68e9956a5b748,25,53),(0x512e81d5ea77b55cb54,25,56),(0x1235b510ac422a7143d4,27,36),(0x3fc42695630b1b479f2,27,54),(0x789b63417fad20b2b0,29,29),(0x9fb2463ea249ab4d90,29,39),(0x7a7c540610a8edf7722,29,52),(0x22e6d59571cdb8b390e,29,54),(0x59c1ab78ad10d34a2ba,29,56),(0x290037f89f663d1e57c,31,36),(0x3341b0ebc247aee4a42,31,50),(0xc91d678c0ea8aec5a9a,32,44),(0x3d1bd478f9ffdeba314,32,57),(0x1212d26b30de9e68f80c,33,36),(0x1a2fee34f7f50cab5962,34,48),(0x6c4121c593ecc7b93c,35,38),(0xca28e51ccc8925a422,35,39),(0x2ab9d3e5e7bf3e1ecc,35,40),(0x25a0fbe6a7094038679e,35,44),(0x43168a465e4995c4b852,35,45),(0x6240c1a26483a068be8,35,57),(0x3b9aa189d63823e08e8,36,38),(0x268af331218b826d9052,36,47),(0x33b255aebf390dd1c14a,36,48),(0x88276c07f5d6b2c05,39,39),(0x1e6b23b7cd20a317949,39,46),(0x19c96fc3b5fad2d00a4,39,49),(0x9c2149619a1893d9b8,39,50),(0x1bce83ac24265ca0e27,39,52),(0x116bac9aec300bf73b9,39,53),(0x13094b0f6f27d8ef2d7,39,55),(0x4d2f0af097f133791b,40,56),(0x215e7995036abcafe5c,40,57),(0x12821210de0f63f59d,41,47),(0x2ab4a3bf7894649aea3,43,52),(0xaf3534eddbcc6bbec3d,44,44),(0x4b544d3c3edfba8b5d1,44,51),(0x51b702ecf78d7d1659e,44,52),(0xa29bd58c652535e21de,44,55),(0x1529677ce7d95584745,45,46),(0xdcbad35bb74547cf2c8,46,55),(0xe1924c1f3d4b1089b9d,47,48),(0x2bf08e6afe4d46452a2,48,50),(0xbb2dc13ae6d584b6073,48,55),(0xad4e68140b3cea1b12a,49,50),(0xbc5e4e993a823d25f79,49,54),(0x9226c4ef8658548270d,49,56),(0x1438e5484f443503475e,50,55),(0x137986c3f8be9fc81238,50,57),(0x1a4be69ac101f91a381e,51,51),(0xfb5db04aa2a4fcc897c,51,52),(0xe82acfbf85ef80e7cbe,52,52),(0x27cfdae539192cfd9e82,52,54),(0x98367c3075189798440,53,53),(0x18c4e735dfecfb3dc26,54,55),(0x75b9569d9a21e3bea01,57,57)]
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
theorem conclusion : AffineWireTree.Solves t1133 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1133

namespace W113Vega13.C00.N1134
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1134
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1134.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x46bfe710f10518c,0x100100111200,[.raw 2 0x37df57f 8 0x12b020131020604]⟩,⟨2,0x18e684d6093d1a4,0x110010000211,[.raw 2 0x35f7ff5 10 0x13202012c0209020606]⟩,⟨2,0x551011ac6b4b3f0,0x210010000111,[.raw 2 0x3df7fd5 20 0x1320264351933642c012804271e121e0d01c80f]⟩,⟨2,0x66a6d7447ef77e0,0x110020000111,[.raw 2 0x35fffd5 8 0x132020136020604]⟩,⟨2,0x271ad60feb13854,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13102013502]⟩,⟨2,0x60bb71d69b0f3c0,0x2000100111100,[.raw 2 0x3fdf55f 10 0x12c0201370133012d06]⟩,⟨2,0x3fa642c585ad8a4,0x1000100121100,[.raw 2 0x1fdf75f 19 0x12c020532052f0220021d02190218020d0a0f]⟩,⟨2,0x4ebb48dd3f11c0,0x1001100111200,[.raw 2 0x1f5f57f 10 0x12c0209040132020604]⟩,⟨2,0x2c90b559700b34c,0x1001120111000,[.raw 2 0x1f5f57f 8 0x136020132020604]⟩,⟨2,0xa73748cb74aaa0c,0x1010010200110,[.raw 2 0x1df7fd7 12 0x1370132012c060135020004]⟩,⟨2,0x112064f5fe725bc,0x2101001010011,[.raw 2 0x377ddf5 10 0x133020137012d012c06]⟩,⟨2,0x3a05f7e0483b870,0x1201001010011,[.raw 2 0x1f7ddf5 10 0x133020137012d012b06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1134.length) := [(0x3c024044c9f8f5ac,0,53),(0x16ead9f8bbd8b3d4,3,26),(0x5b694e58c66f220,6,39),(0x1e3c00ebf682e53c,12,52),(0x3639cd421172c00,13,29),(0x2f95c90a41689b40,13,44),(0x1c4297eaff7a1b16,13,47),(0x17bfcf0a31feea98,13,50),(0x100027f3e46ed948,14,52),(0x3c56a9a80fe4608,15,47),(0x16172cce0ca974e4,16,44),(0x19ef4cb86401df98,16,50),(0xdddac466faf20c4,20,48),(0x54da353267a5d2c,21,55),(0x13fdff9adb6e50,22,25),(0xf97abc126a59df0,22,36),(0x60cefb222aeb542,22,47),(0x44ba0baed81cac,22,52),(0x5b3e6c1d5a17d18,23,25),(0x968b231fa0aabb8,25,34),(0x646f0a3fcdcef0,25,40),(0xab17a337f50d578,25,45),(0x617106e39cc46c2,25,47),(0x11926b5d4473647c,25,54),(0x13f75a00e844bdc8,26,36),(0x1b0ca5b0a835f8ba,26,44),(0x2a21ad645d277d0,27,36),(0xec9b04003a3158,29,36),(0x1dc4bdbccae58c,29,38),(0xcc1d00f832b744,29,39),(0xee41a7cd473ef20,29,44),(0x399ce83f11e4368,29,46),(0x104e971791dd038,29,48),(0xc69f07ef389cf8c,29,50),(0x105f21b162b6d27c,29,54),(0x3879036fadf50c4,29,55),(0x269f5e8555b02dc8,31,36),(0x7ac63adec60c,31,39),(0x6083cfa5215d744,31,46),(0x7c019c31b5d7a0e,31,47),(0x3fd780772846d98,31,52),(0x8b29338e6d5e70c,31,53),(0x13102176b05970c,31,54),(0xc54565f48763dc,33,44),(0xda6fd4e4cc10d8,33,47),(0xcc7314a29452810,33,50),(0x1188b0848b5a8bb0,33,55),(0x3672b80b1496e814,36,46),(0xecdcebabc655118,36,48),(0xe128b33d1341dbc,36,49),(0x22a13bed2d93ec6,39,44),(0x33d64e1f16a313c,39,46),(0x3eba76aa00a694,39,48),(0x3760a17a17c6d84,39,52),(0x128658ec32a5932,40,47),(0x6e9c095bdb3ebc,40,52),(0x2d7e4707806ea8,42,52),(0x41fbff7f27a4be4,44,47),(0x3ce8946325f2a34,45,46),(0x5e444f5d875ecb4,45,53),(0x282e359049be9b5e,46,46),(0x1e2110f93ffda2d6,46,48),(0xcead77ddfa48ff4,46,49),(0x160ee9727aae2c2a,46,50),(0x3725fbae614ad356,46,54),(0x2dbbdc845ee092ac,46,55),(0x14cc74403e85d0c1,47,49),(0x2231806e8aef3239,47,50),(0x3182126dab805d16,48,55),(0x2a7426f0a8e8f2de,49,50),(0x13555be49273ea16,49,52),(0xdf70aed4c66254e,49,55),(0xe24da0981109a54,50,50),(0x61f6833815f41f5e,50,55),(0x30325c8e0e5218e4,51,51),(0x26f2b737839c08b6,51,55),(0xfa5aca4d463b318,52,55),(0x2743c4d5520408f6,55,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t1134 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1134

namespace W113Vega13.C00.N1138
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1138
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1138.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x4c729fa86c88db800138,0x110101001120,[.raw 2 0x35ddf5f 8 0x135020130022204]⟩,⟨2,0x45ac94df8064b4ad04c6,0x110010000211,[.raw 2 0x35f7ff5 10 0x13202012c0209020606]⟩,⟨2,0x1f966efd4e4b66dffcba,0x1010010000211,[.raw 2 0x1df7ff5 10 0x13602012b0209020606]⟩,⟨2,0xf0ad37f9af09dc1312c,0x1000100111200,[.raw 2 0x1fdf57f 10 0x12c0201320209020606]⟩,⟨2,0x1e2b4c5cd7512cda7f4,0x111011000211,[.raw 2 0x3575ff5 10 0x1320209020606012c02]⟩,⟨2,0x364f0ab735ae2b3bc698,0x110101020001,[.raw 2 0x35ddffd 23 0x134020a3705350a330a30052e1e23021a061802141413]⟩,⟨2,0x19e2e8c6bdc59a2b540c,0x100100121100,[.raw 2 0x37df75f 33 0x12b0201af3619354b3303f4304b2f02f72e08280727281d0a1628155a0d04d819]⟩,⟨2,0x248e473dd263e5591728,0x2000100111100,[.raw 2 0x3fdf55f 23 0x12c0219361934323319321931192f022803270a196413]⟩,⟨2,0x28ae7b9b14b2bc3ff0e,0x111011002011,[.raw 2 0x3575ff5 6 0x12f02012c02]⟩,⟨2,0x1fefcd68ae8e71611bda,0x1001010121110,[.raw 2 0x1f77757 23 0xa3705350a330a30052e1e23021a061802141413013402]⟩,⟨2,0xca3013e909be6c7504,0x1000100112100,[.raw 2 0x1fdf5df 6 0x12c02012f02]⟩,⟨2,0x19e043e43032360cb74a,0x110100101120,[.raw 2 0x35df75f 8 0x135022204013002]⟩,⟨2,0x232fa9ef7c9d2fe92ebc,0x1101001020011,[.raw 2 0x177dff5 8 0x13302012e020704]⟩,⟨2,0x5c2a46581b53ce14494,0x10110121100,[.raw 2 0x3dd775f 8 0x12e020704013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1138.length) := [(0x1b23109c7ebdc3ea262c,0,40),(0x26945fae89257d8e73cc,3,26),(0x4255b83b445b8d397232,6,39),(0x55baf5bd630ee27ae500,9,39),(0x182e980d71e460b8504,13,18),(0x4d4aa0ef38a75c9fb14,13,23),(0x141383a8330d26b8a4e8,14,25),(0x3df7223c08fe4c54a13c,14,34),(0x8760d91b5cce8633e4a4,14,36),(0x365f28db75008df0694a,14,47),(0x634d33be72aafb57a736,15,44),(0x41767bd2ad63ccb6a2f4,15,47),(0x3a9356c437070174397a,16,43),(0x9f8cf57bb4cf0cdde284,16,53),(0x1430925312a7fe20a032c,17,34),(0x841e01e99ada5425f90c,17,44),(0xa923cfaf25e29f92423c,17,55),(0x5245e21bb05efd06339c,18,35),(0x2d48b0128957c84f0f88,18,46),(0x966a0dba0308055c85ea,18,47),(0xc0b8ed24b66f4491244,18,51),(0x6a86d629d04e55b24aac,18,54),(0x96f4d89774cb46ec374,19,54),(0x1203239ab4bc192a8b24,21,29),(0x9cf96446c57b36b17408,21,34),(0x527a0aa45d67d9aa3ea2,21,55),(0x128af7e68f99b1da32704,22,50),(0x386993ba0e0cf8bbef24,22,54),(0x29168a612f3ebb5afd26,22,55),(0xbdb45e9d6595564f6f54,23,35),(0x2e2255a18b6403a1c2e,23,38),(0x584902f2413db383584,23,39),(0x8d457423b36df424581c,23,46),(0x13d4fd0701f701413944,24,24),(0x258fb205dec072fc5e94,24,25),(0x3b078a567e8185a849c4,25,25),(0x1d0a297ff8fc55d60fa,25,38),(0x42dce131290b1e669872,25,49),(0x75016a675828d4b22ddc,25,50),(0x182575708d16557ed95e,25,51),(0x31f49301e066e91f0248,26,34),(0xd7453e0e23a951a0000,26,44),(0x41a94578576686f85f06,26,51),(0x295e172345d4d01613c0,26,55),(0xd4c1d2dc441ae3a3628,27,44),(0x34e565cb471566dff4fe,27,55),(0x3a043794078b154ab1d4,28,52),(0xa4feba08c959d140834,29,32),(0x2957fdb2893b5ad4e80,29,38),(0x10475e81acb2d2b5b210,29,46),(0x443ae4a29303f69b7fe2,29,52),(0x7122d58113d6ab281808,29,53),(0x3225e5ac7bf82f505bf8,31,35),(0x35f971f7041036b695e4,31,55),(0x4d8bfabbeae23d30e3d8,32,34),(0x47918968ff57b2343cc4,33,34),(0x3c8f2784736b389bea4,33,47),(0x35551b3217904b43fd8,33,54),(0x118104185e51577a2528,35,42),(0x15893859c9686381ecbc,39,44),(0x805f793c5340637d2e9,39,46),(0x8ecedfd822c46b2830d,39,48),(0x4b23361dec730d5cd8a,39,52),(0xc13a6e6782fe4c61851,40,46),(0x9d893dad24957b77de8,40,47),(0x2ca6f22a6fbbcfc568a,40,49),(0xd4c6b8eb332a288849e,40,52),(0x475ec6d6cf97e10ff0,40,53),(0xd2d6601c23adde3dd0d,40,54),(0x138a2f86589e8fcf5943,43,43),(0xca551aa5c7de6ee6e241,44,45),(0x3206556b599634c950d7,45,46),(0x266fe4d0b5187da7733a,45,47),(0xbb23073a32a5fbdf8b5f,45,53),(0xa002b8e843ea21772a48,45,55),(0xaf439a0d35076d8d8cdd,50,54),(0x1186f711f79a2d9a0a23f,51,51),(0x3ffa15eadd54d1ba458,54,54)]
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
theorem conclusion : AffineWireTree.Solves t1138 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1138

namespace W113Vega13.C00.N1139
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1139
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1139.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x268c5c911b49ec322de,0x111011020011,[.raw 2 0x3575ff5 19 0x532052f0220021d02190218020d0a0f012c02]⟩,⟨2,0x99a403ebe0abd273ece,0x110101001210,[.raw 2 0x35ddf77 19 0x135023c3719343c32012a0126141a1818550f]⟩,⟨2,0x821dce60a99093ed5ca,0x2111011000011,[.raw 2 0x3575ff5 30 0x193701c83601c8337d321930642f0c280d27281d1e191e0e03f417012c02]⟩,⟨2,0xf4373d19470144c8dde,0x1000100121100,[.raw 2 0x1fdf75f 19 0x12c020532052f0220021d02190218020d0a0f]⟩,⟨2,0x496d1580a0639dfa116,0x110110200110,[.raw 2 0x35d7fd7 43 0x1963404f13201e12e01e12b012a03291f2703902402de220a1e501d0196195018058a1b0137012f012c06]⟩,⟨2,0x729054370ba82cd5afc,0x110110201110,[.raw 2 0x35d7f57 29 0xf320a2f052e0f2b0a22081e041d021902180217041408102d19013702]⟩,⟨2,0xa5065cdab864ee9405e,0x1001010110201,[.raw 2 0x1f775fd 19 0x3c3719343c32012a0126141a1818550f013502]⟩,⟨2,0x849d798539e99db640e,0x110100121100,[.raw 2 0x35df75f 25 0x6433643201c82e642b0128012703261e1c1e10029313013002]⟩,⟨2,0x104878881900e4cd65c0,0x1101001020011,[.raw 2 0x177dff5 8 0x13302012e020704]⟩,⟨2,0x8a8e066c997b1545afa,0x110010000112,[.raw 2 0x35f7fd7 19 0x1320205370535052c021d0417021602120f0f]⟩,⟨2,0x717f3b90aa5918fb59e,0x1010010000211,[.raw 2 0x1df7ff5 25 0x1360205370535052f0a2b0220021b0219021802110a090f15]⟩,⟨2,0x2b7b9be46e65290342,0x1010010000112,[.raw 2 0x1df7fd7 23 0x136020a3705350a2f0f2b0a22021d021b041702121413]⟩,⟨2,0x4638d5a10e0eea405a4,0x210010000111,[.raw 2 0x3df7fd5 23 0x13202193719331930192f322c322b022803270a1d4b13]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1139.length) := [(0x225662788f8bd9209e4e,1,51),(0xe1d94c8b48d00bc7ee,3,40),(0xf7f89ece784110c83c,13,29),(0x6ea92e1b54fde2049cc8,13,34),(0x93d80fe27839aeba89c,13,44),(0x41ca283ea4b9334e0d5a,13,47),(0xf701c69d2225f7f8c18,13,54),(0x6148bc66ef8de16d228,14,34),(0x19fd2979834e6406f00,15,46),(0x1380e4770f6c6f4c250e,15,54),(0x23ce838d8aa39c79a2c,16,29),(0x2acf0b4f5892240a3c24,16,50),(0x14664b4eef7120401b28,16,53),(0x2de4c654c6e05e599ec,16,54),(0x2161405f7657ab8f23c0,17,34),(0x2d9cbf88bc1a5dfa910,17,47),(0x1ce63b87b36a2b47f7c,18,54),(0xffbb7a42430a7153c8c,19,34),(0x14736f7938b92fb08894,19,47),(0x37f945ae825f9a13f46,19,50),(0x1f2d0bde49dd564617f8,20,24),(0x2356fe65d702f9ba51d8,20,45),(0x266b03b851aa1a6c13b8,20,55),(0x89a2ddfb6d25f406878,21,34),(0x1ad08f3bc753ffb5ce0,21,47),(0x6997ae6c9bbddd48186,22,54),(0x228033a576e517fb74d2,23,47),(0x7c8f7824f42ba5f320,24,24),(0x8b7eb9e34df1fe036c,24,40),(0x3d51bc6952a41463e79a,24,55),(0x9ec5de7c3b23c210f14,25,29),(0x3895686871e114288ba,25,39),(0xeaeed30febfbb7fcd12,25,50),(0xf9f69805485fb30a426,25,55),(0x4006a910ae95497e3424,26,34),(0x208e1a3b06226c00ab2a,26,54),(0x9f300ae4f255ff1cc08,29,32),(0x5e1b9930d022aadc2f4,29,33),(0x100688b2aa3072d3c82,29,41),(0x4a7e982832e40cf84,29,42),(0xd65e69bce8a5db36108,29,51),(0xc811849edd5d4103e52,29,54),(0x18dc70477a17389dbca2,30,46),(0x22137268408a84f6f18,31,46),(0x25e1169bcb1ac7616c8,32,34),(0xc18305c68e3b6956150,32,46),(0xd5cb810dfad99587362,32,53),(0x172e6ea49887b19a6224,33,34),(0x6c7b252459d2cdc6fb8,34,39),(0xaeb14a60c2ad4a7146,34,41),(0xcce92cfa0d345e00,36,38),(0x14afe6b64ecb51771d8,36,39),(0x489df6e38780e86674a,36,40),(0x3cdedd5c57da75b6b456,36,49),(0xf7b5cfe1195b600ad230,36,55),(0x1dd840f8160018c825f,38,46),(0x2014c9b202b8c23fc4,38,53),(0x458d722fa62b3cf82,39,39),(0x3fd857d80da7848bb7e,39,46),(0x2b8c933fdf813341d42,39,50),(0x10decc1922e4ae377c94,39,53),(0x9dff3acaaa6b5a8e09,39,55),(0x22c0b10e08c6a2ddb26,40,46),(0xf0929d1b75ecef9964,40,47),(0x23d763a1ee66e2aa784,40,53),(0x811dfdf800340176cd,41,47),(0x146927a8786548c6edf,41,50),(0xb15b6252b61fad9e76,42,46),(0x7b8efef131fbba23c1a6,43,44),(0x8fbb128ae8e719d1cf5,44,47),(0x8e60317b915f47d60fd2,44,51),(0x303fe0e26f13342f216b,45,45),(0x6a7ed5eb041c8134bf38,45,46),(0x4832541829fcf70a92e,45,54),(0x1b2e0e21a553817211c,47,54),(0x1daa4a7e72049ce2ffa6,47,55),(0xa47b7262d2d26d9d2ff8,50,53),(0x59e6ea786d51be1b22e7,51,53),(0xbfbb9f3c44d13d00519,51,54)]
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
theorem conclusion : AffineWireTree.Solves t1139 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1139

namespace W113Vega13.C00.N1141
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1141
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1141.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x1a4d6790c6778cf36dd8,0x110101001120,[.raw 2 0x35ddf5f 8 0x135020130022204]⟩,⟨2,0x44e16611c3a122c8652,0x101101211000,[.raw 2 0x375dd7f 10 0x1360201310224022306]⟩,⟨2,0x1468a73e9474790ec38,0x102101111000,[.raw 2 0x37dd57f 6 0x13602013102]⟩,⟨2,0xc90946c822b1105f1e8,0x1000100121100,[.raw 2 0x1fdf75f 19 0x12c020532052f0220021d02190218020d0a0f]⟩,⟨2,0x8210a94d50239312bac,0x100100121100,[.raw 2 0x37df75f 8 0x12b020130020a04]⟩,⟨2,0x6f2151f5cc58add5dc2,0x110010000211,[.raw 2 0x35f7ff5 10 0x13202012c0209020606]⟩,⟨2,0x946b9e6060914131e70,0x1000100111200,[.raw 2 0x1fdf57f 10 0x12c0201320209020606]⟩,⟨2,0x46d516baf98e8d07758,0x100100111200,[.raw 2 0x37df57f 8 0x12b020131020604]⟩,⟨2,0x1cc0e9cf4641a2082148,0x210010000111,[.raw 2 0x3df7fd5 20 0x1320264361933642c012804271e121e0d01c80f]⟩,⟨2,0x221c6d43dd9e6337b9e0,0x110101020001,[.raw 2 0x35ddffd 23 0x134020a3705350a330a30052e1e23021a061802141413]⟩,⟨2,0xc21778c098908c0ff96,0x110100101120,[.raw 2 0x35df75f 8 0x135022204013002]⟩,⟨2,0x6c1c1cd88569074847c,0x1001010121110,[.raw 2 0x1f77757 23 0xa3705350a330a30052e1e23021a061802141413013402]⟩,⟨2,0xced64927526f2dc332a,0x1101001020011,[.raw 2 0x177dff5 8 0x13302012e020704]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1141.length) := [(0xbb31ef65b605a132592,0,39),(0x4932bb82d31ac801ab6,0,40),(0x52d0f8d45130054b204,2,55),(0xf21945f232650a3b430,3,15),(0x19b071f1bdfef1455f0c,3,16),(0x75dfa5a2e31c41268c,6,29),(0x431794a8ea53597f24,6,39),(0x1f32c6f9a973587bc690,14,34),(0x97571ad7627dc8b70fa,15,47),(0x70fa10c62246c1ce4a2,16,44),(0xd413d02cc6e0c193c8a,16,50),(0xe1cba19282731b1bc90,16,51),(0x28c78e0ffc01a6524310,16,53),(0x117ad746bc8dcc002240,17,34),(0x5b349d4807ca25a8b594,17,44),(0x37433f5cd6bf33b7c52a,17,55),(0x51d0d49c059bc14b55dc,18,35),(0x529248c83b354e6453b6,18,46),(0x505360d8ac753e8de432,18,47),(0x2ff6e07f462ece6263de,18,51),(0xf5a36872e23286a74d0,19,51),(0x130e512320999c8a3838,20,52),(0x5c3b8cf2b469012cd7c,21,29),(0x2fc87b00b58895e458e4,21,34),(0x203d67380079a2e7cc0,21,39),(0xdc8e79bf346408f209a,21,55),(0x10be9043a764179e29f4,22,35),(0x1c2e41d5c7cb3ce4504,22,40),(0x18b63d80d631c2275522,22,44),(0x1285cf426c113a7c4d34,22,50),(0x68fee8d48177d8a7e2b0,23,35),(0x41ba0b9764acb322bc,23,39),(0x8e3fadabda68c801512,23,46),(0x4887d1e8012a926afac,24,24),(0x199de13c68bdfcd6845c,24,25),(0x1d1b4bbee9a7484d6194,24,54),(0x104fcb47eda0b21cdcbc,25,25),(0xba682366f5fdd85ab44,25,29),(0x96cded263fd9f96a05a,25,37),(0x2884bfe2c89f8d95354,25,49),(0x43f4402e467e9c2ce34c,25,50),(0x22a03113bcb2e51a1d94,26,44),(0x35f7a0380cf7bcb335aa,26,50),(0x177acc6353e8965246c8,26,51),(0x22dc96ed1dc586dd7e16,26,55),(0x27f9c8ec07a1ab78a64,27,39),(0x1052bfb49e22792ec4ce,27,54),(0x1ccf043b29a26817cb18,28,44),(0xe27b2ee823dc74bdb5c,29,32),(0x14429d78cfe1514c0922,29,52),(0x468de6d5a447d8e0a196,29,53),(0x27ae55e89b5b69460964,31,35),(0x348efaaef2fb6fdbfc2,31,47),(0x25d1347a44fb16148f38,31,55),(0x3a30c69c43f97f7052f8,32,34),(0x49a2f74a04cf6ac3550c,32,36),(0x16f7f6524cdbab5da22,32,47),(0x1bbbeff0bf5450a7708,33,55),(0x2495dea0b4cf350b03e,35,42),(0x5c0e4f6ccd8e7814b72,36,38),(0x9131d1acc57ed874456,39,44),(0x1aff913817ca923ea19,39,48),(0x548de9202895b1628a8,39,49),(0x31a2d5ff103e076af5a,39,53),(0x8929ede4b39079fc245,39,54),(0x96229b69a7a35aa0dd,40,47),(0x65ad8b7bcfa995b5e6d,40,49),(0xdf49962022a53d59ac1,40,52),(0x67cdcce6792f6ae9849,40,53),(0x33e0432fd35c9ecc99d,42,46),(0x17b7d4ae30536af77bb,42,47),(0x2266018a7199ea7189f,42,48),(0x4e7eb767a9342e9836de,43,44),(0x58f21690d1fadfbc54,44,55),(0x43670847fd2a1c59e9c4,45,46),(0x80fdae31e7176bbffdec,45,55),(0x5f06bc4e02c30307efc,47,52),(0x50afa1e82740ce5fdcbc,51,51),(0x253534e30ec86e5aee95,54,54)]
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
theorem conclusion : AffineWireTree.Solves t1141 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1141

namespace W113Vega13.C00.N1142
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1142
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1142.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x1358d8c569a1536,0x111011020011,[.raw 2 0x3575ff5 19 0x532052f0220021d02190218020d0a0f012c02]⟩,⟨2,0x123a38f28312f21e,0x110101001210,[.raw 2 0x35ddf77 19 0x135023c3719343c32012a0126141a1818550f]⟩,⟨2,0x772801fb44fa114,0x1000100121100,[.raw 2 0x1fdf75f 19 0x12c020532052f0220021d02190218020d0a0f]⟩,⟨2,0xb3edfa74040faae,0x110110201110,[.raw 2 0x35d7f57 29 0xf320a2f052e0f2b0a22081e041d021902180217041408102d19013702]⟩,⟨2,0x66a0ada52248446,0x110100121100,[.raw 2 0x35df75f 25 0x6433643201c82e642b0128012703261e1c1e10029313013002]⟩,⟨2,0x18cdaf04018e3ba,0x1001010110021,[.raw 2 0x1f775fd 8 0x130022204013502]⟩,⟨2,0x5b822d1356c9d00,0x210010000111,[.raw 2 0x3df7fd5 20 0x1320264361933642c012804271e121e0d01c80f]⟩,⟨2,0x8d912692508eb48,0x110010000112,[.raw 2 0x35f7fd7 19 0x1320205370535052c021d0417021602120f0f]⟩,⟨2,0x1734ac42f89b61c0,0x1101001020011,[.raw 2 0x177dff5 8 0x13302012e020704]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1142.length) := [(0x1c2ff94a797533b2,1,51),(0xd709517be5a319a,3,40),(0x1f9d64c6287dd380,3,51),(0xb0944dd2a9c09e0,13,29),(0xb6ba9ac5577f58e,13,47),(0x16f68a5db2dd64a2,14,47),(0x934eedd62574dc6,15,46),(0x9858c79e26231ea,15,47),(0x24925f07798b8d0,16,29),(0x37ae11321a9f3772,16,44),(0x1353752d858f7eae,16,46),(0x183e01756398d160,16,47),(0x38f6eb554197a674,16,50),(0x313d55e85698c76,16,53),(0x1086a66d0e5c99ec,17,34),(0x588917749117e18,17,46),(0x5070e0b6e1143b8,18,47),(0xa67d86658cf5400,18,50),(0x4856e320d01956e,18,53),(0x219ab591d6974eea,19,50),(0x4c136e385b3eae,20,38),(0xb851870dc8bf8c,20,39),(0x1ff07b0540487a6,20,40),(0x6a189729beeb328,20,43),(0x4579e07128c887da,20,49),(0xdc7d6ee18c93170,20,51),(0x31e22bf34f23f2d0,20,54),(0x3a9dffadae2058a8,20,55),(0x6a2c4b6cc41c9b8,22,34),(0x15b406fd55124d0,22,46),(0x25a3df7bce339440,24,34),(0x1541a15f2493cb8,24,39),(0x6a925cfd38740,24,40),(0x1056dacb8ff7ba9c,24,45),(0xb4c93e991ee731e,24,46),(0x1644a58f2108766c,24,52),(0x9065366b70de67c,25,29),(0x27d396354bbe868,25,39),(0x16aef7932b3c2f64,25,50),(0xc02d845d5374284,26,34),(0xa2102aaa6661448,29,31),(0x19f00d0181988c0,29,40),(0x13d5694b3626a74a,29,44),(0xf279d5b245e74fc,29,51),(0x46f423217ba66a9e,29,53),(0x1a9555906be697ee,29,55),(0xb8f063c8cec02e8,30,46),(0xb75f2e979d439e8,32,46),(0xd3f20601ae2811e,32,47),(0x38d00932ef4308da,33,50),(0x1a5bacc2f719bbc6,34,49),(0xded71d6ab13dc6ac,34,51),(0x1cfd57997e9ee8e4,34,53),(0xedf27e34c6ff406,36,39),(0x64f64a0267f9b6e,36,40),(0x1da85efb87e39d86,36,45),(0x34a189f36d42e4b8,36,52),(0x911a26222395f51c,36,54),(0x1b37ab282c6108152,36,55),(0x41f75d506001157,38,46),(0xb98fc9bfb3e89,39,47),(0x7fb2c52f3aae2f2,39,50),(0xc7672d2ed916206,39,53),(0xddcfe51722aff1,39,54),(0x1065bbedcc859da,40,44),(0x4d726477b6f625,40,46),(0x6aa19d39c28129,40,53),(0x3eda7cb61b48a00,41,50),(0x36b094831b42800,42,46),(0x10d7884de5860bc,42,47),(0x1b47bef6ff1d018d,43,46),(0x6e7489b4755adffc,43,53),(0x29dc48042cdd75d3,44,44),(0x666ea50bd37a2fc5,44,49),(0x799da291f08ffb7e,44,51),(0x36de0a456b4793d7,45,45),(0x8afc07f5110fff4c,45,46),(0x104b71d2fba57b52,45,54),(0x924d24128b590f0,47,55),(0x3ca22415f81c8eee,51,53),(0xe76e97d5496027c,53,53),(0x27c53740c42e27a4,54,54),(0xd178556c7e302f7f,54,55)]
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
theorem conclusion : AffineWireTree.Solves t1142 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1142

namespace W113Vega13.C00.N1144
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1144
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1144.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x25aeec97a826a332ce6984,0x210010001110,[.raw 2 0x3df7f57 24 0x1360201af350293340b2a0426281a6e136e12461105d511]⟩,⟨2,0x5a56b10e6b931b2efdb84,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13102012b020604]⟩,⟨2,0xaedf7906077266a4e21b6,0x110010000211,[.raw 2 0x35f7ff5 10 0x13202012c0209020606]⟩,⟨2,0x30558eb52eb02f35a1c86,0x1001101111200,[.raw 2 0x1f5d57f 10 0x12c0209020606013202]⟩,⟨2,0x162f2f2080316201095764,0x1001020110001,[.raw 2 0x1f7f5fd 31 0x13502019636019630092701260196240a2132205a1f0a1e1e1d1e18039017]⟩,⟨2,0x1e1d126caf74c8e87d4aee,0x120101010001,[.raw 2 0x37dddfd 26 0x1340232361935323319304b2e042701260a1928160a14019615]⟩,⟨2,0x5d42d6192af4d7ccc9128,0x110101020001,[.raw 2 0x35ddffd 26 0x134024b361933192e322c03270226141d321a1e190a18019615]⟩,⟨2,0xa5065d240bb01e2a4b7e0,0x1021010101110,[.raw 2 0x1f77757 26 0x32361935323319304b2e042701260a1928160a14019615013402]⟩,⟨2,0x3c732a9dfe52ba3b5021c,0x100100121100,[.raw 2 0x37df75f 29 0x12b02193664341933193101af30642e012804270a191e16140d01af17]⟩,⟨2,0x49eeaec80efcaa48f2fd2,0x110101021110,[.raw 2 0x35ddf57 24 0x4b3619304b2c0327022632210a201e1d1419019613013502]⟩,⟨2,0x8ce0b6e785f409ba649ca,0x110100021100,[.raw 2 0x35dff5f 28 0x1360134012c020908012a01290128012701261421141a461901af11]⟩,⟨2,0x8d1c8129f8ecbc26cf2ca,0x110120001110,[.raw 2 0x35dff57 21 0xa360a24011d011b0118011401120a0f0135020604]⟩,⟨2,0x57bcbf8ae1fb368717d14,0x110101020011,[.raw 2 0x35ddff5 39 0x32365f341933192c012701962432231221301d1c190a16081001be1901360135012c020902060a]⟩,⟨2,0x216dc6d88edcfd8adb4e4,0x1001010121110,[.raw 2 0x1f77757 26 0x4b361933192e322c03270226141d321a1e190a18019615013402]⟩,⟨2,0xd0174afb3908a599e06f6,0x1000100112100,[.raw 2 0x1fdf5df 6 0x12c02012f02]⟩,⟨2,0x251cec3230eb637dc0d20,0x1001010120011,[.raw 2 0x1f777f5 33 0xf361435052c0a24041d021a06190216021404131e1501360134012c020902060a]⟩,⟨2,0x8ffdff614b3f4b1cd2088,0x1101001020011,[.raw 2 0x177dff5 35 0x133020293360196347d32058a2e052908280226641f1e1e01821901be181e1505d519]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1144.length) := [(0x889c32b68d52f6deffa00,3,38),(0x105fcdcd11f0ba47d109c,9,41),(0x23a791713fc4b70ff4bc4c,14,18),(0x25854a96dca094e5f377ac,14,22),(0xc659a0074f6b3895e1f28,14,31),(0x587f2728ab0e50ccbf678,14,54),(0x1d7ccb2f5b1f64cd0c3c8,15,54),(0x5288b5b880e509fd3a78,16,22),(0x632521715e9a2a1f9fc42,16,44),(0x3adb1b80f9f5c9357e658,16,51),(0x77d9d771c55fa62465fec,17,29),(0xc4b7f4f3db16f749c3d0,17,43),(0x18bbb19181a9fda5c6ed1a,17,44),(0x1fd4f1c8ad2a2c4a09bd28,18,22),(0x1dc6568b96068b7cc32b60,18,32),(0x207d95f1f4cf072475be70,18,46),(0x130fe784a8c22602c6ec8e,18,51),(0x135a137b046dccd439781c,19,44),(0x5bba2ad718c71e3087fc80,19,51),(0xe248052419986a728716c,21,25),(0x17a6fd8a65df82c9e6b04,21,30),(0x8d76aaffae4618f2a72e8,21,31),(0x19f1ad903984d7eb15430,21,39),(0x1c2c331f9c3bd823722ae,21,42),(0x34766f9354d77ac890fc,22,22),(0x7352fa9c588b9d23fc38,22,40),(0x9ee8ea7f0df06a327d82,22,42),(0x9603d0057cd87d3d07592,22,45),(0x1d8c687f3e7cc7fddbf0f8,22,50),(0x20cb92a074c7eb127fba8,23,23),(0x8a9c2e668f466855bfba4,23,27),(0x13168bef6f59043f9fadc,23,39),(0xaa7c15b9cf021c7afeb9c,24,47),(0x6c050380693358e1d633c,25,25),(0xb194ae6c1a9185ad87614,25,27),(0x246af265c2812461694f0,25,28),(0x4b5ef449d525ab0264d58,25,29),(0x10dec98063a622bfe860a,25,42),(0x21430ff48ade92f63a22f2,26,44),(0x1144722f2bd786f4d85606,26,54),(0x2a6ea03099e80df4ef342,27,39),(0x307eaf178daef02d9422d8,28,44),(0x4b8ba93eda7e73a0adda,28,48),(0x10eb5866964eebd170dc3c,29,29),(0x6c093e1b151a3d2df0d1c,29,32),(0x1b3e1b516a36b430862fe,29,38),(0xae4df15855153e32d36,29,40),(0x7236203c30e315e67988c,29,42),(0x1ac909680d40e65cae674,31,31),(0x20c48fe38354ccd7f1ec6,31,38),(0x7363527c471fcf5bfe9e8,31,49),(0x1d5b5e15bf0dfd523d812e,31,54),(0x1e37dd4c5765c7d9df24,32,32),(0x5d4f577bedb01f9b2ce9c,32,33),(0x275f5d4cf9287ae7b18a0,33,43),(0x86c1100f1ffe99b9c0296,33,44),(0x3c7671ed8f0528530ce85c,33,50),(0x4370c6b3bb52bccc566de4,33,52),(0x2383a9c0ec680dda301a08,33,54),(0x4b3c02f1faf4044306a10,35,38),(0xf1cdbdfcaa774a6cb31c,35,41),(0x4667710c4467208b1603a,35,42),(0x39040731b23e96deec1ae,36,38),(0x6a9c91c04f4a682bdc54c,38,44),(0x3ba635c1c7be5454b22f,39,39),(0x6e219cfd859c9316d207,39,42),(0x48b08cb686145208b1a7c,39,43),(0x23d05599045319aca3b51,39,44),(0x32a20ff149a5fa2d64c7f,39,46),(0x3bac23b126405635591ec,40,46),(0x62a3ece77f1cdf380585f,40,47),(0xe42013c610593bd35b88b,42,44),(0x4ba6c1e4262a89d8850de,42,46),(0x1d6001901b1457e704fc9,42,51),(0x13a10b7871ed12714ceaa3,42,54)]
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
theorem conclusion : AffineWireTree.Solves t1144 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1144

namespace W113Vega13.C00.N1146
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1146
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1146.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x24089,0x110101020001,[.raw 2 0x35ddffd 14 0x1340201370130012c022302090a]⟩,⟨2,84887,0x1000100121100,[.raw 2 0x1fdf75f 19 0x12c020532052f0220021d02190218020d0a0f]⟩,⟨2,28939,0x1000100111200,[.raw 2 0x1fdf57f 10 0x12c0201320209020606]⟩,⟨2,59870,0x1001020110001,[.raw 2 0x1f7f5fd 8 0x135020137020604]⟩,⟨2,8079,0x100100121100,[.raw 2 0x37df75f 8 0x12b020130020a04]⟩,⟨2,86910,0x100100111200,[.raw 2 0x37df57f 8 0x12b020131020604]⟩,⟨2,81803,0x110210001110,[.raw 2 0x35f7f57 6 0x13702013602]⟩,⟨2,49393,0x1001010121110,[.raw 2 0x1f77757 14 0x1370130012c022302090a013402]⟩,⟨2,63429,0x110121001110,[.raw 2 0x35ddf57 8 0x137020604013502]⟩,⟨2,0x19914,0x1101001020011,[.raw 2 0x177dff5 8 0x13302012e020704]⟩,⟨2,0x1c10e,0x110010000211,[.raw 2 0x35f7ff5 10 0x13202012c0209020606]⟩,⟨2,577,0x110010000112,[.raw 2 0x35f7fd7 10 0x132020136012f012c06]⟩,⟨2,36833,0x110101021110,[.raw 2 0x35ddf57 12 0x1370133012e020608013502]⟩,⟨2,1491,0x110120001110,[.raw 2 0x35dff57 8 0x137020135020604]⟩,⟨2,0x1fdd1,0x1001101111002,[.raw 2 0x1f5d57f 10 0x136012f012c06013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1146.length) := [(1392,0,0),(2863,0,1),(2956,0,2),(2745,0,3),(2017,0,4),(2654,0,5),(2680,0,6),(2923,0,7),(2901,0,8),(2579,0,9),(3373,0,10),(2584,0,11),(2988,0,12),(1509,1,1),(3155,1,2),(2714,1,3),(2924,1,4),(2532,1,5),(2301,1,6),(2954,1,7),(2633,1,8),(2744,1,9),(2448,1,10),(2545,1,11),(2385,1,12),(31081,1,39),(0xb75d8,1,51),(1981,2,2),(2525,2,3),(2225,2,4),(1902,2,5),(1804,2,6),(3253,2,7),(2968,2,8),(2314,2,9),(3289,2,10),(2114,2,11),(2402,2,12),(1384,3,3),(2910,3,4),(2862,3,5),(2887,3,6),(2616,3,7),(2654,3,8),(2791,3,9),(2536,3,10),(2859,3,11),(2753,3,12),(28654,3,18),(0x43872f,3,35),(13082,3,38),(44614,3,39),(0x1a7ba,3,40),(0x1fce5d,3,43),(0x6e1b4,3,44),(0x28320f,3,48),(0xf0ddd,3,50),(0x1bbbd1,3,53),(1493,4,4),(3274,4,5),(3395,4,6),(2630,4,7),(2696,4,8),(3295,4,9),(2034,4,10),(3405,4,11),(2641,4,12),(1659,5,5),(3326,5,6),(2335,5,7),(2488,5,8),(3046,5,9),(2116,5,10),(3144,5,11),(2860,5,12),(1693,6,6),(2265,6,7),(2527,6,8),(3001,6,9),(2137,6,10),(3176,6,11),(2942,6,12),(63582,6,39),(1479,7,7),(2835,7,8),(2551,7,9),(2910,7,10),(2403,7,11),(2507,7,12),(0x37f7a,7,44),(1427,8,8),(2586,8,9),(3065,8,10),(2491,8,11),(2704,8,12),(1531,9,9),(2030,9,10),(3049,9,11),(2514,9,12),(0xf5c44,9,35),(0x188ba,9,39),(2017,10,10),(1969,10,11),(3061,10,12),(1608,11,11),(2752,11,12),(1553,12,12),(0x4b9b8,12,47),(12026,13,22),(80965,14,47),(0xb5817,18,46),(67127,18,47),(0x5c36f,20,35),(13156,22,35),(2929,22,38),(0x3b45c,22,46),(61240,22,51),(0x4204a,22,55),(0x2de7d,24,35),(0x3a4b9,24,36),(0x2b114,24,44),(7934,25,39),(0x2e8c2,29,32),(85154,29,35),(11400,29,38),(4879,29,39),(24149,29,50),(0x4b608,29,51),(9601,30,39),(19276,31,39),(0x29e46,31,55),(0x521ca,32,34),(0x8e93b,34,46),(0x138a31,34,48),(0x1b929f,34,51),(707,35,40),(0xcfb33,35,43),(0x5d825,35,44),(65768,35,45),(0x1a535b,35,49),(0x72a96,35,51),(0x10f978,35,53),(9421,36,38),(0x2975d0,36,46),(0x143dd6,36,47),(0x21c8eb,36,51),(54818,38,44),(602,39,39),(30803,39,43),(47933,39,46),(0x159f71,43,44),(0xaa7af,43,48),(0x33447,43,55),(0x8294f,44,47),(0x4d020,44,55),(0x94870,45,46),(0xb16cc,45,47),(0x1fc76,46,50),(0x5b123,46,52),(0xdb8f9,47,51),(0xa4013,47,52)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(39364,![2,-4,-3,0,-2,1,-3,-1,0,1,4,1,4]),(1672,![8,16,23,3,-8,-10,-2,-34,-16,-24,-3,40,15]),(2104,![6,24,3,0,-4,-13,-13,6,-12,32,-23,-16,40]),(327,![10,8,40,-8,-25,-30,-30,18,13,-17,35,-26,-6]),(347,![19,-27,-18,0,-18,4,10,-11,5,-19,40,-9,30]),(744,![16,17,40,0,-21,-26,-33,16,-17,-33,6,1,12])]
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
theorem conclusion : AffineWireTree.Solves t1146 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1146

namespace W113Vega13.C00.N1148
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1148
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1148.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x15f2c1a0955a9e6308,0x110001021011,[.raw 2 0x35fdf75 27 0x138023237323401af327d2c032a04270326321d3219781801fa15]⟩,⟨2,0x134fb4c54038495610,0x210010000111,[.raw 2 0x3df7fd5 23 0x13202193719331930192f322c322b022803270a1d4b13]⟩,⟨2,0xc7133107eaf538394,0x110010000112,[.raw 2 0x35f7fd7 21 0x132020a37052f0a2c021f021d0217021402120f11]⟩,⟨2,0x1515370d4caf3f2248,0x1000100121100,[.raw 2 0x1fdf75f 35 0x12c0201c83803a93201c82f012813260a1f0a1e01be1d1e1a01aa1946180a0d05a319]⟩,⟨2,0x566d21fda7e26208,0x1001100111200,[.raw 2 0x1f5f57f 10 0x12c0209040132020604]⟩,⟨2,0x1f1d97e9de12383d4,0x1000100111200,[.raw 2 0x1fdf57f 10 0x12c0201320209020606]⟩,⟨2,0x343b49a6341ea35dc,0x110110001112,[.raw 2 0x35d7f57 8 0x12d020104013702]⟩,⟨2,0x6569b5fbe537b1970,0x110110201110,[.raw 2 0x35d7f57 27 0x5380a350a32052f052d142b0a1e041d0219081406102d17013702]⟩,⟨2,0x6d3f78632a80dfbb4,0x1101001020011,[.raw 2 0x177dff5 8 0x13302012e020704]⟩,⟨2,0x6cab6e5f8c8c024,0x1011010000112,[.raw 2 0x1d77fd7 12 0x131020137012f012b022408]⟩,⟨2,0x8fbb87a6e1c8eeaec,0x1001001210001,[.raw 2 0x1f7ddfd 27 0x1370205380a350a32052f052d142b0a1e041d0219081406102d17]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1148.length) := [(0x79c683792e126d470,3,40),(0x1b7996a07a61077d4fc,3,53),(0x213480bfb4a16087f4,13,47),(0x106af6286089b536a4,13,50),(0x4ecb4e06927ce68c,15,46),(0xf696e8ca811914a10,16,29),(0x1aad3f7acb63b94ae,16,39),(0x1b56f13568a9692760,16,47),(0x487f15af4294e06038,16,50),(0xd12ea87d694b8df6a,16,56),(0x60632bbfaae3f1ca,17,39),(0x15759bc02acdb807fc,17,55),(0xfe144ff416fee2f38,18,29),(0x1ac3b91202c2d5bc4,18,39),(0xaecce9ff31c013978,19,29),(0x2370f6422e8e105c64,19,50),(0x1e5e780285c928bfa,20,39),(0x5dae2022f1223d6dc,20,52),(0x443da9a1ed45ce144,22,39),(0x11fe8927c29685e0c0,22,44),(0xe82b9dfc538d08a4,22,50),(0xae222df14ec31bca4,22,52),(0x356b12674669e12110,22,53),(0x22576cf5a627e568e4,22,56),(0x7bc439d5859a0b738,24,46),(0x8777a8913463e4630,25,25),(0x450d206bc534bf1120,25,36),(0xbdedc8bbb9fdeaa28,25,50),(0xcee25788c0c5ca66c,25,52),(0x1a54c299a58364548,25,55),(0xf85345512eecf0ba,26,39),(0x1ffd85c99327e208fc,26,50),(0x402c258022e00aef0,29,29),(0x3b94f8ca3a20b89c30,29,34),(0x269a1cd3873cfeef60,29,36),(0x4538b503f5265f2,29,39),(0x4c228c00be36e8a4,29,40),(0x135b85ddfea1b9ace0,29,43),(0x4b24ae22cb00d222e0,29,47),(0x2c5cb6631b93be4352,29,56),(0x336f210d4885807278,31,46),(0x2ce230c00db1d2474,31,48),(0x273888951153bd1c8,33,39),(0x1983ea0c65cdc7c498,33,50),(0x35fcbb0c05ed9dda4,34,40),(0x10e08518def9df0d830,34,44),(0x9a10419b8ee489d30c,34,56),(0x3895bd2449cd7797c,36,38),(0x47838532ca135eb2fc,36,46),(0x23765a85939dfc33c,36,48),(0x38ccfde54542c85fbc,36,52),(0x3e54cbf732b27b4ae0,36,53),(0x1f3abf76bb4394708,38,46),(0x23fdfba33600a69a,39,39),(0x7547b82bd2508baab,39,43),(0x3049b4aaeeb1f470d,39,51),(0xb4831d174cd2a3922,39,56),(0x999df48adb9fb95f0,40,44),(0x210f1adca2673bd7c,40,46),(0x1a9e0064f48863fa2,40,50),(0xf7320fdecdc82248,40,56),(0x245dc4a8e50aa0166,41,50),(0xa03ad7cb3f468b052,41,55),(0x15412c07cfa3b85a22,43,43),(0x10059a80203c7e881f2,43,44),(0xf34ff7b6448d42374,43,46),(0x26549efa2fe34c4eac,43,55),(0xb095c54865a105932,44,46),(0xaceb70fe72d06e5f3c,44,49),(0xe10b045ed651b500b4,44,51),(0xa5d5776652aab77ebe,44,56),(0x88eebfbe47d52ac7f,45,56),(0x1e69fef6c891a846e8,46,48),(0x60c2c8c6b5ae436ae,46,51),(0x616ce080b6d37f5954,47,52),(0x91da679d01f220b5b0,47,53),(0x595eeaf78941eb95c3,49,56),(0x334db187d5cebc8618,51,55),(0x27318187d3b2507a57,51,56),(0xa78ab58e4375786291,56,56)]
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
theorem conclusion : AffineWireTree.Solves t1148 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1148

namespace W113Vega13.C00.N1149
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1149
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1149.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 22 → CachedRows.Data := ![⟨2,0x166a4e6cf0792c89d574,0x1102001010011,[.raw 2 0x17fddf5 10 0x133020138012f012e06]⟩,⟨2,0x9405fb3091f988b65c4,0x110201010001,[.raw 2 0x35fddfd 12 0x134020138012f012c020108]⟩,⟨2,0x4bf48952e624ce0b0b8,0x110201011001,[.raw 2 0x35fdd7d 12 0x134012f012c060138020104]⟩,⟨2,0x15320b30577a541f29a,0x110101010002,[.raw 2 0x35dddff 16 0x13402013801370132022f022c02010c]⟩,⟨2,0x661d9f1e3628a6818da,0x110101011002,[.raw 2 0x35ddd7f 20 0x134012f012c06013801370132012f012c02010c]⟩,⟨2,0x9ae665957b8419c1f58,0x1001010101112,[.raw 2 0x1f77757 16 0x13801370132022f022c02010c013402]⟩,⟨2,0x21dc868830a1d3222e2,0x1001210100110,[.raw 2 0x1f777d7 12 0x1380201040134012f012c06]⟩,⟨2,0x37b03dbcfe9078b0c04,0x112001011011,[.raw 2 0x35fdd75 10 0x133012f012e06013802]⟩,⟨2,0x76fea4dfc52d312b52,0x110201010011,[.raw 2 0x35fddf5 12 0x1340201040138012f012c06]⟩,⟨2,0x2bdc04f1e55c8f8df2a,0x1000100111200,[.raw 2 0x1fdf57f 10 0x12c0201320209020606]⟩,⟨2,0x16af246b304e7cd84a,0x1000200111100,[.raw 2 0x1fff55f 28 0x12c0202ac381934193202c52f0929012764245a1f781d0a1904bf15]⟩,⟨2,0x10ab9c60492b312393f4,0x1000100121100,[.raw 2 0x1fdf75f 19 0x12c020532052f0220021d02190218020d0a0f]⟩,⟨2,0xdc6a490ef22727717c,0x110110001112,[.raw 2 0x35d7f57 8 0x12d020104013702]⟩,⟨2,0xdaaf17d5b7828db3094,0x110110200110,[.raw 2 0x35d7fd7 35 0x1938193501af324b2e642b0329072764240a1e141d1e190a1401c8190137012f012c06]⟩,⟨2,0xbbd97e46c4008e04b2a,0x210010000111,[.raw 2 0x3df7fd5 23 0x13202193719331930192f322c322b022803270a1d4b13]⟩,⟨2,0x134f2fd25aaadab056a,0x110010000211,[.raw 2 0x35f7ff5 10 0x13202012c0209020606]⟩,⟨2,0xe65e794fbc5ad5fc3a,0x110010001211,[.raw 2 0x35f7f75 16 0x132012f012c0601380133012e020608]⟩,⟨2,0x200a9fb3897535d9b82,0x1001001210001,[.raw 2 0x1f7ddfd 27 0x1370205350a320a2f052e052d142b081e041d0419061408102d17]⟩,⟨2,0x4c429de58d0c8235c9a,0x100101111002,[.raw 2 0x37dd57f 12 0x137012f012b022408013102]⟩,⟨2,0x27fb518a7027df4b5ac,0x1001001110002,[.raw 2 0x1f7d5ff 8 0x13702012d020104]⟩,⟨2,0x5f005f798e06d23013e,0x110100121100,[.raw 2 0x35df75f 25 0x6433643201c82e642b0128012703261e1c1e10029313013002]⟩,⟨2,0x3dd232c30ce2461852,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13102012b020604]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1149.length) := [(0x20376cb9e665e30b3e4,13,22),(0x1a5972b90c0454c2c924,13,47),(0x12df601b93acc64b059a,13,50),(0x1ea407adbfe6f51eb6da,15,44),(0x3b096ec83ba81c887db0,16,50),(0x2b7eaf9e6601008a7816,16,51),(0x643bb3e90fd91f807e2,17,44),(0x31754c8f85f311314a4,18,51),(0x1c6b67ca46fb64ed6934,20,50),(0x1aa3d32d14cfc2f0ee74,21,50),(0x4cab1b20fd61b110c5e,21,55),(0x2a6ed4d22691aa6db0,22,40),(0x21c0dbbfbef45a9f39d2,22,44),(0x149a6666540818b15dd8,22,46),(0x2efdde6195debb8105a,22,52),(0x3ea3e83fb5c6301a0124,23,46),(0xaa0f29f1e68b2926e24,23,47),(0x2e973197ced93d5c0f2,23,50),(0xdbf1428b472a15c0a4,24,25),(0x4da1672538ea7b6f864,25,31),(0xeec33a4f52d11b99e14,25,32),(0x241ddbe2a8e8e4a89924,25,43),(0x31136e8e5f30fd97eb08,25,47),(0x2e37e55d68872082833c,25,48),(0x1c9b09ce9680fc704a7e,25,55),(0x3789d217adf0f517daba,25,56),(0x28d0d28b9e65f0f49a0,26,39),(0x40f7a3e440da554658,27,39),(0x20b5604c7a155b3abba6,28,44),(0x16ff3d7bf9ebd1531d4,29,29),(0x22a3a8d19d9d4517ca8,29,36),(0x4a7c208e81469ca71cc,29,39),(0x102ea2ce7b9ee7f5fae,29,40),(0xecc741f68c9cc84cc8c,29,43),(0x50bbdd812895248e0556,29,52),(0x718bb3b0a5c1766e1b0,29,56),(0x2a1c3e887ff5c025268,30,31),(0x21fbd18235e059c464,30,55),(0x141f4e71e112c76d537c,31,32),(0xc3b33f62ebb01027568,31,47),(0x4495419fe9620b9ad0a,31,48),(0x27410418228cff6f81fe,32,43),(0x2a28caf38edc6f85e65c,32,56),(0x16b0fee8b1b2b8ca41be,33,43),(0xcabf943a84936fcb65c,33,47),(0x1f005496cdf7488492e4,33,50),(0x6d3abf41481689ebd44,36,38),(0x9b4d975ffd35755266a,38,44),(0x5883e92ed9871ceae4a,38,47),(0x333ffad9435de1bf2e7,38,50),(0x309975dec4b4dd292eb,38,55),(0xa23aaafd5c68d90b6b,39,39),(0x298d6b5ae3518e9dff9,39,43),(0xb9d2e2a2009d264f670,39,46),(0x2889f4f8138aeb5d1f5,39,48),(0x25a9ccac1ae7561c953,39,49),(0x2bbeb7ffb2806aa9c2e,39,50),(0x13fd701e61bb04f5503,39,55),(0x297cf2cd5f4e149b276,39,56),(0x3e0fb90f3d37ce04ac5,40,47),(0x64b707c77aed650b0,40,52),(0x149bceeacbdb3bb63a4,40,55),(0x1b6b384b6ce711ae5fa,41,47),(0x1ae7706746b98176682,41,50),(0x30fc9b238b5e2a9d841,42,55),(0xd6b45aa931151fd50f8,43,43),(0x81c17f9e3f8b969646b5,43,51),(0x5129778f18a1efbb4119,46,56),(0x7fc5460aec8f11554a24,48,56),(0x4dc7bb12ac4b8bbc3647,51,51)]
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
theorem conclusion : AffineWireTree.Solves t1149 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1149

namespace W113Vega13.C00
open QuadraticCertificate FlatCases
theorem solve1149 : AffineWireTree.Solves t1149 goal := N1149.conclusion
theorem solve1148 : AffineWireTree.Solves t1148 goal := N1148.conclusion
theorem solve1147 : AffineWireTree.Solves t1147 goal := AffineWireTree.combine t1147 l1147 goal solve1148 solve1149
theorem solve1146 : AffineWireTree.Solves t1146 goal := N1146.conclusion
theorem solve1145 : AffineWireTree.Solves t1145 goal := AffineWireTree.combine t1145 l1145 goal solve1146 solve1147
theorem solve1144 : AffineWireTree.Solves t1144 goal := N1144.conclusion
theorem solve1143 : AffineWireTree.Solves t1143 goal := AffineWireTree.combine t1143 l1143 goal solve1144 solve1145
theorem solve1142 : AffineWireTree.Solves t1142 goal := N1142.conclusion
theorem solve1141 : AffineWireTree.Solves t1141 goal := N1141.conclusion
theorem solve1140 : AffineWireTree.Solves t1140 goal := AffineWireTree.combine t1140 l1140 goal solve1141 solve1142
theorem solve1139 : AffineWireTree.Solves t1139 goal := N1139.conclusion
theorem solve1138 : AffineWireTree.Solves t1138 goal := N1138.conclusion
theorem solve1137 : AffineWireTree.Solves t1137 goal := AffineWireTree.combine t1137 l1137 goal solve1138 solve1139
theorem solve1136 : AffineWireTree.Solves t1136 goal := AffineWireTree.combine t1136 l1136 goal solve1137 solve1140
theorem solve1135 : AffineWireTree.Solves t1135 goal := AffineWireTree.combine t1135 l1135 goal solve1136 solve1143
theorem solve1134 : AffineWireTree.Solves t1134 goal := N1134.conclusion
theorem solve1133 : AffineWireTree.Solves t1133 goal := N1133.conclusion
theorem solve1132 : AffineWireTree.Solves t1132 goal := N1132.conclusion
theorem solve1131 : AffineWireTree.Solves t1131 goal := AffineWireTree.combine t1131 l1131 goal solve1132 solve1133
theorem solve1130 : AffineWireTree.Solves t1130 goal := N1130.conclusion
theorem solve1129 : AffineWireTree.Solves t1129 goal := AffineWireTree.combine t1129 l1129 goal solve1130 solve1131
theorem solve1128 : AffineWireTree.Solves t1128 goal := AffineWireTree.combine t1128 l1128 goal solve1129 solve1134
theorem solve1127 : AffineWireTree.Solves t1127 goal := N1127.conclusion
theorem solve1126 : AffineWireTree.Solves t1126 goal := AffineWireTree.combine t1126 l1126 goal solve1127 solve1128
theorem solve1125 : AffineWireTree.Solves t1125 goal := N1125.conclusion
theorem solve1124 : AffineWireTree.Solves t1124 goal := N1124.conclusion
theorem solve1123 : AffineWireTree.Solves t1123 goal := AffineWireTree.combine t1123 l1123 goal solve1124 solve1125
theorem solve1122 : AffineWireTree.Solves t1122 goal := N1122.conclusion
theorem solve1121 : AffineWireTree.Solves t1121 goal := AffineWireTree.combine t1121 l1121 goal solve1122 solve1123
theorem solve1120 : AffineWireTree.Solves t1120 goal := AffineWireTree.combine t1120 l1120 goal solve1121 solve1126
theorem solve1119 : AffineWireTree.Solves t1119 goal := AffineWireTree.combine t1119 l1119 goal solve1120 solve1135
theorem solve1118 : AffineWireTree.Solves t1118 goal := N1118.conclusion
theorem solve1117 : AffineWireTree.Solves t1117 goal := N1117.conclusion
theorem solve1116 : AffineWireTree.Solves t1116 goal := N1116.conclusion
theorem solve1115 : AffineWireTree.Solves t1115 goal := AffineWireTree.combine t1115 l1115 goal solve1116 solve1117
theorem solve1114 : AffineWireTree.Solves t1114 goal := AffineWireTree.combine t1114 l1114 goal solve1115 solve1118
theorem solve1113 : AffineWireTree.Solves t1113 goal := N1113.conclusion
theorem solve1112 : AffineWireTree.Solves t1112 goal := N1112.conclusion
theorem solve1111 : AffineWireTree.Solves t1111 goal := AffineWireTree.combine t1111 l1111 goal solve1112 solve1113
theorem solve1110 : AffineWireTree.Solves t1110 goal := AffineWireTree.combine t1110 l1110 goal solve1111 solve1114
theorem solve1109 : AffineWireTree.Solves t1109 goal := N1109.conclusion
theorem solve1108 : AffineWireTree.Solves t1108 goal := N1108.conclusion
theorem solve1107 : AffineWireTree.Solves t1107 goal := N1107.conclusion
theorem solve1106 : AffineWireTree.Solves t1106 goal := N1106.conclusion
theorem solve1105 : AffineWireTree.Solves t1105 goal := AffineWireTree.combine t1105 l1105 goal solve1106 solve1107
theorem solve1104 : AffineWireTree.Solves t1104 goal := N1104.conclusion
theorem solve1103 : AffineWireTree.Solves t1103 goal := AffineWireTree.combine t1103 l1103 goal solve1104 solve1105
theorem solve1102 : AffineWireTree.Solves t1102 goal := AffineWireTree.combine t1102 l1102 goal solve1103 solve1108
theorem solve1101 : AffineWireTree.Solves t1101 goal := AffineWireTree.combine t1101 l1101 goal solve1102 solve1109
theorem solve1100 : AffineWireTree.Solves t1100 goal := AffineWireTree.combine t1100 l1100 goal solve1101 solve1110
theorem solve1099 : AffineWireTree.Solves t1099 goal := N1099.conclusion
theorem solve1098 : AffineWireTree.Solves t1098 goal := N1098.conclusion
theorem solve1097 : AffineWireTree.Solves t1097 goal := AffineWireTree.combine t1097 l1097 goal solve1098 solve1099
theorem solve1096 : AffineWireTree.Solves t1096 goal := N1096.conclusion
theorem solve1095 : AffineWireTree.Solves t1095 goal := N1095.conclusion
theorem solve1094 : AffineWireTree.Solves t1094 goal := AffineWireTree.combine t1094 l1094 goal solve1095 solve1096
theorem solve1093 : AffineWireTree.Solves t1093 goal := N1093.conclusion
theorem solve1092 : AffineWireTree.Solves t1092 goal := N1092.conclusion
theorem solve1091 : AffineWireTree.Solves t1091 goal := AffineWireTree.combine t1091 l1091 goal solve1092 solve1093
theorem solve1090 : AffineWireTree.Solves t1090 goal := AffineWireTree.combine t1090 l1090 goal solve1091 solve1094
theorem solve1089 : AffineWireTree.Solves t1089 goal := N1089.conclusion
theorem solve1088 : AffineWireTree.Solves t1088 goal := AffineWireTree.combine t1088 l1088 goal solve1089 solve1090
theorem solve1087 : AffineWireTree.Solves t1087 goal := AffineWireTree.combine t1087 l1087 goal solve1088 solve1097
theorem solve1086 : AffineWireTree.Solves t1086 goal := AffineWireTree.combine t1086 l1086 goal solve1087 solve1100
theorem solve1085 : AffineWireTree.Solves t1085 goal := AffineWireTree.combine t1085 l1085 goal solve1086 solve1119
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

theorem solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
    have v2 : Valid t2 x := by
      refine push_valid 38 t1 ⟨l1, false⟩ x v1 ?_
      change 0 ≤ evalLinear l1 x
      rw [e1]
      exact hpos 4412 (by decide)
    have e2 : evalLinear l2 x = signedMass w 3469 := eval_mask w 3469 l2 (by decide +kernel)
    have v3 : Valid t3 x := by
      refine push_valid 38 t2 ⟨l2, false⟩ x v2 ?_
      change 0 ≤ evalLinear l2 x
      rw [e2]
      exact hpos 3469 (by decide)
    have e3 : evalLinear l3 x = signedMass w 1340 := eval_mask w 1340 l3 (by decide +kernel)
    have v4 : Valid t4 x := by
      refine push_valid 38 t3 ⟨l3, false⟩ x v3 ?_
      change 0 ≤ evalLinear l3 x
      rw [e3]
      exact hpos 1340 (by decide)
    have e4 : evalLinear l4 x = signedMass w 4404 := eval_mask w 4404 l4 (by decide +kernel)
    have v1082 : Valid t1082 x := by
      refine push_valid 38 t4 ⟨negLinear l4, true⟩ x v4 ?_
      change 0 < evalLinear (negLinear l4) x
      rw [evalLinear_neg, e4]
      exact neg_pos.mpr (hneg 4404 (by decide))
    have e1082 : evalLinear l1082 x = signedMass w 4819 := eval_mask w 4819 l1082 (by decide +kernel)
    have v1083 : Valid t1083 x := by
      refine push_valid 38 t1082 ⟨l1082, false⟩ x v1082 ?_
      change 0 ≤ evalLinear l1082 x
      rw [e1082]
      exact hpos 4819 (by decide)
    have e1083 : evalLinear l1083 x = signedMass w 5767 := eval_mask w 5767 l1083 (by decide +kernel)
    have v1084 : Valid t1084 x := by
      refine push_valid 38 t1083 ⟨l1083, false⟩ x v1083 ?_
      change 0 ≤ evalLinear l1083 x
      rw [e1083]
      exact hpos 5767 (by decide)
    have e1084 : evalLinear l1084 x = signedMass w 3207 := eval_mask w 3207 l1084 (by decide +kernel)
    have v1085 : Valid t1085 x := by
      refine push_valid 38 t1084 ⟨l1084, false⟩ x v1084 ?_
      change 0 ≤ evalLinear l1084 x
      rw [e1084]
      exact hpos 3207 (by decide)
    exact solve1085 x (fun j => hw.nonneg _) (weights_mass w hw) v1085
  obtain ⟨s, h0, hm, he⟩ := hs
  refine ⟨s, h0, hm, ?_⟩
  rw [quadratic_eq_classical] at he
  exact he
end W113Vega13.PhysicalCase

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H3_R1.H1 := W113Vega13.PhysicalCase.solution
