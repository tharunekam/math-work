prelude
import Support26407PredecessorForcing
import Support26407FactorForms
import Support26407ZeroSorted

namespace Support26407BCDEBeyondThirtyEightCriterion
open Force8191Euler Support26407PackingMass Support26407PackingLedger
open Support26407PredecessorForcing Support26407PackingPhysical
set_option maxRecDepth 65536
set_option maxHeartbeats 16000000

def cutoff (K : List Nat) := eulerNum K / (2*K.prod - eulerNum K)
def scaledNum (K : List Nat) := eulerNum K * ((exceptionalFloor+1)*(exceptionalFloor+1))
def scaledDen (K : List Nat) := 2*K.prod*(exceptionalFloor*exceptionalFloor)
def upper (K : List Nat) := scaledNum K / (scaledDen K - scaledNum K)

/-- All squarefree subproducts of the unused ordinary anchors. -/
private def subproducts : List Nat → List Nat
  | [] => [1]
  | x::xs => let tail := subproducts xs; tail ++ tail.map (x * ·)

private theorem selected_mem (A : List Nat) (f : Nat → Bool) :
    (A.filter f).prod ∈ subproducts A := by
  induction A with
  | nil => exact List.mem_cons_self
  | cons x xs ih =>
    by_cases hx : f x = true
    · simp only [List.filter_cons, hx, if_true, List.prod_cons, subproducts]
      exact List.mem_append_right _ (List.mem_map.mpr ⟨_, ih, rfl⟩)
    · have no : f x = false := Bool.eq_false_iff.mpr hx
      simp only [List.filter_cons, no, Bool.false_eq_true, if_false, subproducts]
      exact List.mem_append_left _ ih

def check (K : List Nat) (lo hi : Nat) : Bool :=
  (subproducts (Support26407ZeroSorted.fastAnchors K)).all fun t =>
    decide (hi + 1 < t) || (List.range 50).all fun a =>
      (List.range 10).all fun b => decide (¬ (lo + 1 < 2^a * 41^b * t ∧ 2^a * 41^b * t ≤ hi + 1))

/-- The finite tests sufficient to require two more ordinary factors beyond a
known core. All arithmetic and successor search conditions are executable. -/
structure Checked (K : List Nat) : Prop where
  smaller : scaledNum K < scaledDen K
  twoBound : upper K + 1 < 2^50
  fortyOneBound : upper K + 1 < 41^10
  emptyBox : check K (cutoff K) (upper K) = true

/-- No filtered squarefree subproduct of the true unused anchors, multiplied
by arbitrary powers of 2 and 41, produces a successor in the singleton window. -/
theorem exclude_form {K : List Nat} {q a b : Nat} (cert : Checked K)
    (lo : cutoff K < q) (hi : q ≤ upper K)
    (form : q+1 = 2^a * 41^b *
      (Support26407FactorForms.selected (unusedAnchors K) (q+1)).prod) : False := by
  let t := (Support26407FactorForms.selected (unusedAnchors K) (q+1)).prod
  change q+1 = 2^a * 41^b * t at form
  have tp : 0 < t := by
    apply Nat.pos_of_ne_zero
    intro hz
    rw [hz, Nat.mul_zero] at form
    omega
  have ha : 0 < 2^a := Nat.pow_pos (by decide)
  have hb : 0 < 41^b := Nat.pow_pos (by decide)
  have an : 2^a ≤ q+1 := by
    rw [form]
    exact Nat.le_trans (Nat.le_mul_of_pos_right _ hb) (Nat.le_mul_of_pos_right _ tp)
  have bn : 41^b ≤ q+1 := by
    rw [form]
    exact Nat.le_trans (Nat.le_mul_of_pos_left _ ha) (Nat.le_mul_of_pos_right _ tp)
  have tn : t ≤ q+1 := by rw [form]; exact Nat.le_mul_of_pos_left _ (Nat.mul_pos ha hb)
  have twoBound := cert.twoBound
  have fortyOneBound := cert.fortyOneBound
  have aSmall : a < 50 := by
    apply Classical.byContradiction
    intro no
    have powLe := Nat.pow_le_pow_right (n:=2) (by decide) (Nat.le_of_not_gt no)
    omega
  have bSmall : b < 10 := by
    apply Classical.byContradiction
    intro no
    have powLe := Nat.pow_le_pow_right (n:=41) (by decide) (Nat.le_of_not_gt no)
    omega
  have member : t ∈ subproducts (Support26407ZeroSorted.fastAnchors K) := by
    rw [← Support26407ZeroSorted.agree]
    exact selected_mem _ _
  have step := List.all_eq_true.mp cert.emptyBox t member
  rcases Bool.or_eq_true_iff.mp step with large | small
  · have := of_decide_eq_true large
    omega
  · have inner := List.all_eq_true.mp small a (List.mem_range.mpr aSmall)
    have no := of_decide_eq_true (List.all_eq_true.mp inner b (List.mem_range.mpr bSmall))
    apply no
    rw [← form]
    omega

private theorem commute_num (n f q l : Nat) : n*q*f*l = n*f*q*l := by ac_rfl

private theorem commute_den (d f q l : Nat) : (2*d*f)*q*l = 2*(d*q)*f*l := by ac_rfl

private theorem positive {V : List Nat} {u v seed : Nat} (h : Support V u v seed)
    (q : Nat) (hq : q ∈ V) : 0 < q :=
  Nat.lt_trans Nat.zero_lt_one (h.ordinary q hq).1.1

/-- A putative singleton remainder cannot lie above the upper endpoint:
even its maximal allowed exceptional multiplier then falls short of balance. -/
theorem singleton_upper {V : List Nat} {K : List Nat} {u v seed q : Nat} (h : Support V u v seed)
    (cert : Checked K) (part : V.Perm (K ++ [q])) : q ≤ upper K := by
  apply Classical.byContradiction
  intro no
  have diff : 0 < scaledDen K - scaledNum K := Nat.sub_pos_of_lt cert.smaller
  have step : scaledNum K < (scaledDen K - scaledNum K)*q := by
    rw [Nat.mul_comm]
    exact (Nat.div_lt_iff_lt_mul diff).mp (Nat.lt_of_not_ge no)
  have sum : scaledNum K + (scaledDen K-scaledNum K) = scaledDen K := by
    have := cert.smaller
    omega
  have head : scaledNum K * (q+1) < scaledDen K * q := calc
    _ = scaledNum K*q + scaledNum K := Nat.mul_add_one _ _
    _ < scaledNum K*q + (scaledDen K-scaledNum K)*q := Nat.add_lt_add_left step _
    _ = scaledDen K*q := by rw [← Nat.add_mul, sum]
  have num : eulerNum (K ++ [q]) = eulerNum K*(q+1) := by simp [eulerNum]
  have den : (K ++ [q]).prod = K.prod*q := by simp
  apply Support26407PackingMass.exclude (U := 0) (D := 1) h.binaryFloor h.otherFloor
    V (K ++ [q]) [] (positive h) (by simpa using part) (by decide) (fun _ => 0)
    (by simp) (by decide +kernel) _ h.balance
  rw [num, den, Nat.sub_zero]
  calc
    _ = (scaledNum K*(q+1))*L := commute_num _ _ _ _
    _ < (scaledDen K*q)*L := Nat.mul_lt_mul_of_pos_right head (by decide : 0<L)
    _ = _ := commute_den _ _ _ _

/-- A checked squarefree successor window rules out both the empty and the
singleton remainder for any physical core; it gains two support entries. -/
theorem two_more {V K : List Nat} {u v seed : Nat} (h : Support V u v seed)
    (known : K ⊆ V) (kd : K.Nodup) (cert : Checked K) : K.length + 2 ≤ V.length := by
  have laws := Support26407FactorSupport.laws_of_seed h.distinct kd known
    h.child h.unique h.seedExclusive h.binaryCongruence
  have part := laws.parts.length_eq
  rw [List.length_append] at part
  have hf : 0 < exceptionalFloor := by decide +kernel
  cases eq : remainder V K with
  | nil =>
    apply False.elim
    apply Support26407PackingMass.exclude (U := 0) (D := 1) h.binaryFloor h.otherFloor
      V K [] (positive h) (eq ▸ laws.parts) (by decide) (fun _ => 0)
      (by simp) (by decide +kernel) _ h.balance
    exact Nat.mul_lt_mul_of_pos_right cert.smaller (by decide : 0 < L)
  | cons q qs =>
    cases qs with
    | cons q' rest =>
      rw [eq] at part
      simp only [List.length_cons] at part
      omega
    | nil =>
      apply False.elim
      have mem : q ∈ remainder V K := by rw [eq]; exact List.mem_cons_self
      have qv := Support26407FactorSupport.outside_mem laws mem
      have lower : cutoff K < q := Support26407PackingFloor.outside_gt_floor
        (Nat.lt_of_lt_of_le hf h.binaryFloor) (Nat.lt_of_lt_of_le hf h.otherFloor)
        V K _ (positive h) laws.parts mem h.balance
      have upperBound := singleton_upper h cert (eq ▸ laws.parts)
      have leaf : ∀ t ∈ remainder V K, ¬ t ∣ q+1 := by
        rw [eq]
        intro t ht dv
        obtain rfl := List.mem_singleton.mp ht
        have one : t ∣ 1 := (Nat.dvd_add_iff_right (Nat.dvd_refl t)).mpr dv
        exact (Nat.not_le_of_lt (h.ordinary t qv).1.1) (Nat.le_of_dvd (by decide) one)
      obtain ⟨a, b, _, form⟩ := Support26407FactorForms.leaf_form laws h.ordinary h.squareFree mem leaf
      exact exclude_form cert lower upperBound form

#print axioms exclude_form
#print axioms singleton_upper
#print axioms two_more
end Support26407BCDEBeyondThirtyEightCriterion
