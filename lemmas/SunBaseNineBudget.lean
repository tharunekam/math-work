import lemmas.PrimitiveChainTruncation
import lemmas.BaseNineCover
import lemmas.Channel3125Offsets

/-! Size of the coordinate modulus obtained by stopping the fixed base-nine
chains. Each non-source weight is charged to its predecessor. The fixed
modulus may contain all source squares and all finite blocker moduli. -/

namespace SunBaseNine.Budget
open PrimitiveSelector.Truncation

/-- The period is the exponent modulus before processing the source.
Weight i belongs to vertex i+1. -/
structure Chain where
  period : Nat
  vertex : Nat → Nat
  weight : Nat → Nat
  period_pos : 0 < period
  nontrivial : ∀ i, 1 < vertex i
  growth : ∀ i, 2 * vertex i ≤ vertex (i+1)
  weight_bound : ∀ i, weight i ≤ 3^(2 * vertex i)

/-- The final vertex has index t+1. Exponent moduli up to t stay within
the threshold and the final exponent modulus crosses it strictly. -/
def Stops (c : Chain) (E t : Nat) : Prop :=
  (∀ j, j ≤ t → c.period * primeProduct c.vertex j ≤ 2*E) ∧
    2*E < c.period * primeProduct c.vertex (t+1)

private theorem exists_stop (c : Chain) {E : Nat}
    (initial : c.period * c.vertex 0 ≤ 2*E) : ∃ t, Stops c E t := by
  have h0 : c.vertex 0 ≤ 2*E/c.period := (Nat.le_div_iff_mul_le c.period_pos).mpr
    (by simpa only [Nat.mul_comm (c.vertex 0) c.period] using initial)
  obtain ⟨t,before,after⟩ := first_crossing c.nontrivial (2*E/c.period) h0
  refine ⟨t, fun j hj => ?_, ?_⟩
  · simpa [Nat.mul_comm] using (Nat.le_div_iff_mul_le c.period_pos).mp (before j hj)
  · simpa [Nat.mul_comm] using (Nat.div_lt_iff_lt_mul c.period_pos).mp after

/-- Uses a fixed choice independent of the requested growth denominator. -/
noncomputable def cutoff (c : Chain) (E : Nat) : Nat :=
  if h : c.period * c.vertex 0 ≤ 2*E then Classical.choose (exists_stop c h) else 0

theorem cutoff_spec (c : Chain) {E : Nat} (h : c.period * c.vertex 0 ≤ 2*E) :
    Stops c E (cutoff c E) := by
  simp only [cutoff, dif_pos h]
  exact Classical.choose_spec (exists_stop c h)

private theorem prefix_mono (c : Chain) {i j : Nat} (h : i ≤ j) :
    primeProduct c.vertex i ≤ primeProduct c.vertex j := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => exact Nat.le_trans ih (Nat.le_of_lt (primeProduct_step c.nontrivial _))

private theorem index_le_prefix (c : Chain) (i : Nat) : i ≤ primeProduct c.vertex i := by
  induction i with
  | zero => exact Nat.zero_le _
  | succ i ih => have := primeProduct_step c.nontrivial i; omega

private theorem earlier_factor (c : Chain) {L t : Nat} (h : L < t) :
    L * c.vertex t ≤ primeProduct c.vertex t := by
  cases t with
  | zero => omega
  | succ j =>
    have factor := Nat.le_trans (index_le_prefix c L) (prefix_mono c (Nat.le_of_lt_succ h))
    exact Nat.mul_le_mul_right _ factor

/-- Any fixed multiple of the penultimate vertex eventually fits inside 2E.
The threshold contains a whole fixed prefix, ensuring that prefix occurs
strictly before the penultimate vertex. -/
theorem penultimate_small (c : Chain) (L : Nat) :
    ∃ E₀, ∀ E ≥ E₀, Stops c E (cutoff c E) ∧ L*c.vertex (cutoff c E) ≤ 2*E := by
  refine ⟨c.period * primeProduct c.vertex (L+1), ?_⟩
  intro E large
  have bound : c.period * primeProduct c.vertex (L+1) ≤ 2*E := by omega
  have init : c.period * c.vertex 0 ≤ 2*E :=
    Nat.le_trans (Nat.mul_le_mul_left _ (prefix_mono c (Nat.zero_le (L+1)))) bound
  have spec := cutoff_spec c init
  refine ⟨spec, ?_⟩
  let t := cutoff c E
  have beyond : L < t := by
    apply Nat.lt_of_not_ge
    intro no
    have le := Nat.mul_le_mul_left c.period (prefix_mono c (Nat.succ_le_succ no))
    have hit := spec.2
    change 2*E < c.period * primeProduct c.vertex (t+1) at hit
    exact (Nat.not_lt_of_ge (Nat.le_trans le bound)) hit
  have hpre := spec.1 t (Nat.le_refl _)
  have pos := c.period_pos
  have plain : primeProduct c.vertex t ≤ 2*E := Nat.le_trans
    (by simpa using Nat.mul_le_mul_right (primeProduct c.vertex t) (show 1 ≤ c.period by omega)) hpre
  exact Nat.le_trans (earlier_factor c beyond) plain

/-- Product of all nonsource coordinate moduli selected in this chain. -/
noncomputable def chainModulus (c : Chain) (E : Nat) : Nat :=
  edgeProduct c.weight (cutoff c E + 1)

private theorem edge_bound (c : Chain) (t : Nat) :
    edgeProduct c.weight (t+1) ≤ 2^(12*c.vertex t) := by
  have h := edgeProduct_bound c.growth (fun i => Nat.le_trans (c.weight_bound i)
    (Nat.pow_le_pow_left (by decide : 3 ≤ 5) _)) t
  calc
    _ ≤ 5^(4*c.vertex t) := h
    _ ≤ (2^3)^(4*c.vertex t) := Nat.pow_le_pow_left (by decide) _
    _ = _ := by rw [← Nat.pow_mul]; congr 1; omega

/-- Integral formulation of log(chain modulus) = o(E). -/
def Subexponential (f : Nat → Nat) : Prop :=
  ∀ D : Nat, ∃ E₀, ∀ E ≥ E₀, (f E)^D < 2^E

theorem chain_subexponential (c : Chain) : Subexponential (chainModulus c) := by
  intro D
  obtain ⟨E₀,h⟩ := penultimate_small c (24*(D+1))
  refine ⟨E₀, ?_⟩
  intro E large
  let p := c.vertex (cutoff c E)
  have hp : 0 < p := Nat.zero_lt_of_lt (c.nontrivial _)
  have hb := (h E large).2
  change 24*(D+1)*p ≤ 2*E at hb
  rw [Nat.mul_assoc, Nat.add_mul, Nat.one_mul] at hb
  have he : (12*p)*D < E := by
    rw [Nat.mul_assoc, Nat.mul_comm p D]
    omega
  calc
    _ ≤ (2^(12*p))^D := Nat.pow_le_pow_left (edge_bound c _) _
    _ = 2^((12*p)*D) := (Nat.pow_mul ..).symm
    _ < _ := Nat.pow_lt_pow_right (by decide) he

private theorem const_subexponential (F : Nat) : Subexponential (fun _ => F) := by
  intro D
  refine ⟨F^D + 1, ?_⟩
  intro E large
  exact Nat.lt_of_lt_of_le (by omega : F^D < E) (Nat.le_of_lt (Nat.lt_two_pow_self (n:=E)))

private theorem mul_subexponential {f g : Nat → Nat}
    (hf : Subexponential f) (hg : Subexponential g) :
    Subexponential (fun E => f E * g E) := by
  intro D
  obtain ⟨A,ha⟩ := hf (D+D)
  obtain ⟨B,hb⟩ := hg (D+D)
  refine ⟨max A B, ?_⟩
  intro E large
  have a := ha E (Nat.le_trans (Nat.le_max_left ..) large)
  have b := hb E (Nat.le_trans (Nat.le_max_right ..) large)
  rw [Nat.pow_add] at a b
  rw [Nat.mul_pow]
  rcases Nat.le_total ((f E)^D) ((g E)^D) with h | h
  · exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ h) b
  · exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ h) a

/-- The fixed component can include 8, 81, the 35 blocker squares, the
stationary 121, and all other source squares. -/
noncomputable def modulus (fixed : Nat) (cs : List Chain) (E : Nat) : Nat :=
  fixed * (cs.map (fun c => chainModulus c E)).prod

theorem simultaneous_budget (fixed : Nat) (cs : List Chain) :
    Subexponential (modulus fixed cs) := by
  apply mul_subexponential (const_subexponential fixed)
  induction cs with
  | nil => exact const_subexponential 1
  | cons c cs ih => exact mul_subexponential (chain_subexponential c) ih

theorem simultaneous_stops (cs : List Chain) :
    ∃ E₀, ∀ E ≥ E₀, ∀ c ∈ cs, Stops c E (cutoff c E) := by
  induction cs with
  | nil => exact ⟨0, by simp⟩
  | cons c cs ih =>
    obtain ⟨A,ho⟩ := ih
    refine ⟨max (c.period * c.vertex 0) A, ?_⟩
    intro E large d hd
    rcases List.mem_cons.mp hd with eq | rest
    · subst d
      have start := Nat.le_trans (Nat.le_max_left ..) large
      exact cutoff_spec c (by omega)
    · exact ho E (Nat.le_trans (Nat.le_max_right ..) large) d rest

/-- These are exactly the nonstationary rows of the verified cover. -/
def activeRows := SunBaseNineCover.rows.filter (fun row => row.prime != 11)

theorem activeRows_length : activeRows.length = 43 := by decide

/-- Includes the stationary prime 11 once and all 43 other source squares. -/
def fixedModulus : Nat :=
  SunChannel3125.M * (SunBaseNineCover.rows.map (fun row => row.prime^2)).prod

theorem cover_budget (chains : SunBaseNineCover.Row → Chain) (D : Nat) :
    ∃ E₀, ∀ E ≥ E₀, (modulus fixedModulus (activeRows.map chains) E)^D < 2^E :=
  simultaneous_budget fixedModulus _ D

/-- One exponent cutoff E serves every active row. The stopping assertions
and the size inequality refer to the same per-row truncations. -/
theorem cover_cutoffs_budget (chains : SunBaseNineCover.Row → Chain) (D : Nat) :
    ∃ E₀, ∀ E ≥ E₀,
      (∀ row ∈ activeRows, Stops (chains row) E (cutoff (chains row) E)) ∧
      (modulus fixedModulus (activeRows.map chains) E)^D < 2^E := by
  obtain ⟨A,ha⟩ := simultaneous_stops (activeRows.map chains)
  obtain ⟨B,hb⟩ := cover_budget chains D
  refine ⟨max A B, ?_⟩
  intro E large
  exact ⟨fun row hr => ha E (Nat.le_trans (Nat.le_max_left ..) large) (chains row)
      (List.mem_map.mpr ⟨row, hr, rfl⟩),
    hb E (Nat.le_trans (Nat.le_max_right ..) large)⟩

#print axioms cover_cutoffs_budget
#print axioms cutoff_spec
#print axioms penultimate_small
#print axioms simultaneous_budget
#print axioms activeRows_length
#print axioms cover_budget
end SunBaseNine.Budget
