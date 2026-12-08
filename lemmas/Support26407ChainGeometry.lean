prelude
import Support26407PackingCosts

/-! Geometric bounds for the canonical reciprocal charge along an actual sequence
of suppliers. Both the starting prime and the last prime are charged. -/
namespace Support26407ChainGeometry

open Force8191Euler Support26407PackingMass Support26407PackingCosts
open Erdos1052.SupportContinuationMass

def ceilUnits (n d : Nat) := (n+d-1)/d

theorem ceil_cover (n : Nat) {d : Nat} (hd : 0 < d) : n ≤ d*ceilUnits n d := by
  have whole := Nat.div_add_mod (n+d-1) d
  have small := Nat.mod_lt (n+d-1) hd
  unfold ceilUnits
  omega

private theorem scaled_ceiling {n d c D : Nat} (hd : 0 < d) (bound : d*c ≤ n*D) :
    c ≤ ceilUnits n d * D := by
  apply Nat.le_of_mul_le_mul_left (c:=d) _ hd
  calc
    d*c ≤ n*D := bound
    _ ≤ (d*ceilUnits n d)*D := Nat.mul_le_mul_right _ (ceil_cover n hd)
    _ = _ := Nat.mul_assoc .. 

/-- The condition records the actual next supplier at every step, including
the edge entering the endpoint. -/
def SupplierSteps : Nat → List Nat → Prop
  | _, [] => True
  | q, p :: later => (∃ k, 2 ≤ k ∧ p = k*q-1) ∧ SupplierSteps p later

theorem supplier_growth {p q k : Nat} (hq : 1 < q) (hk : 2 ≤ k) (edge : p = k*q-1) :
    k*(q-1) ≤ p-1 := by
  have hsplit : k*q = k*(q-1)+k := by
    calc
      _ = k*((q-1)+1) := congrArg (k * ·) (by omega)
      _ = _ := Nat.mul_add_one ..
  omega

private theorem edges_halve {outside : List Nat} {q : Nat} {later : List Nat} (hq : 1 < q)
    (inside : q::later ⊆ outside) (steps : SupplierSteps q later) :
    Halves (cost outside q) (later.map (cost outside)) := by
  induction later generalizing q with
  | nil => trivial
  | cons p later ih =>
    obtain ⟨⟨k, hk, edge⟩, rest⟩ := steps
    have grow : 2*(q-1) ≤ p-1 :=
      Nat.le_trans (Nat.mul_le_mul_right _ hk) (supplier_growth hq hk edge)
    have inner : p::later ⊆ outside := fun _ hx => inside (List.mem_cons_of_mem _ hx)
    exact ⟨cost_halves (Nat.sub_pos_of_lt hq) grow
      (exact_cost outside (inside (List.mem_cons_self ..)))
      (exact_cost outside (inner (List.mem_cons_self ..))), ih (by omega) inner rest⟩

theorem root_charge {outside : List Nat} {q : Nat} (hq : 1 < q) (mem : q ∈ outside) :
    cost outside q ≤ ceilUnits L (q-1) * denominator outside :=
  scaled_ceiling (Nat.sub_pos_of_lt hq) (Nat.le_of_eq (exact_cost outside mem))

private theorem twice_charge {outside : List Nat} {p d : Nat} (hd : 0 < d)
    (small : d ≤ p-1) (mem : p ∈ outside) :
    2 * cost outside p ≤ ceilUnits (2*L) d * denominator outside := by
  apply scaled_ceiling hd
  calc
    _ ≤ (p-1)*(2*cost outside p) := Nat.mul_le_mul_right _ small
    _ = 2*((p-1)*cost outside p) := by ac_rfl
    _ = (2*L)*denominator outside := by rw [exact_cost outside mem, Nat.mul_assoc]

/-- A finite, genuinely linked supplier chain costs at most the unrestricted
reciprocal bound for its first prime. -/
theorem unrestricted {outside : List Nat} {q : Nat} {later : List Nat} (hq : 1 < q)
    (inside : q::later ⊆ outside) (steps : SupplierSteps q later) :
    mass (cost outside) (q::later) ≤ ceilUnits (2*L) (q-1) * denominator outside :=
  Nat.le_trans (chain_mass _ _ (edges_halve hq inside steps))
    (twice_charge (Nat.sub_pos_of_lt hq) (Nat.le_refl _) (inside (List.mem_cons_self ..)))

private theorem cutoff_growth {p q k M : Nat} (hq : 1 < q) (hk : 2 ≤ k) (big : M < k)
    (edge : p = k*q-1) : (M+1)*(q-1) ≤ p-1 :=
  Nat.le_trans (Nat.mul_le_mul_right _ big) (supplier_growth hq hk edge)

/-- The original large-multiplier branch. The whole following chain, starting
with the actual supplier p, is covered by this one rounded cost. -/
theorem above_cutoff {outside : List Nat} {q p k M : Nat} {later : List Nat}
    (hq : 1 < q) (hk : 2 ≤ k) (big : M < k) (edge : p = k*q-1)
    (inside : p::later ⊆ outside) (steps : SupplierSteps p later) :
    mass (cost outside) (p::later) ≤ ceilUnits (2*L) ((M+1)*(q-1)) * denominator outside := by
  have grow := cutoff_growth hq hk big edge
  have pos : 0 < (M+1)*(q-1) := Nat.mul_pos (Nat.succ_pos M) (Nat.sub_pos_of_lt hq)
  have hp : 1 < p := by
    have positive := Nat.lt_of_lt_of_le pos grow
    omega
  exact Nat.le_trans (chain_mass _ _ (edges_halve hp inside steps))
    (twice_charge pos grow (inside (List.mem_cons_self ..)))

/-- The final cost is explicit slack in the geometric bound, including for a
one-element chain where the starting and ending charges coincide. -/
theorem endpoint_slack (c : Nat) (later : List Nat) (steps : Halves c later) :
    (c::later).sum + later.getLastD c ≤ 2*c := by
  induction later generalizing c with
  | nil => simp [List.getLastD]; omega
  | cons d rest ih =>
    have last : (d::rest).getLastD c = rest.getLastD d := by cases rest <;> rfl
    have tail := ih d steps.2
    have stop := steps.1
    rw [last, List.sum_cons]
    omega

private theorem strict_chain {outside : List Nat} {q : Nat} {later : List Nat}
    (large : ∀ p ∈ outside, 1 < p) (inside : q::later ⊆ outside) (steps : SupplierSteps q later) :
    mass (cost outside) (q::later) < 2*cost outside q := by
  have hmem := inside (List.mem_cons_self ..)
  have slack := endpoint_slack _ _ (edges_halve (large q hmem) inside steps)
  let last := (later.map (cost outside)).getLastD (cost outside q)
  have member : last ∈ (q::later).map (cost outside) := List.getLastD_mem_cons
  obtain ⟨p, hp, eq⟩ := List.mem_map.mp member
  have productPos : 0 < (p-1)*cost outside p := by
    rw [exact_cost outside (inside hp)]
    exact Nat.mul_pos (by decide +kernel) (denominator_pos outside large)
  have positive : 0 < last := by
    rw [← eq]
    exact Nat.pos_of_mul_pos_left productPos
  change (cost outside q :: later.map (cost outside)).sum + last ≤ _ at slack
  change (cost outside q :: later.map (cost outside)).sum < _
  omega

theorem unrestricted_strict {outside : List Nat} {q : Nat} {later : List Nat}
    (large : ∀ p ∈ outside, 1 < p) (inside : q::later ⊆ outside) (steps : SupplierSteps q later) :
    mass (cost outside) (q::later) < ceilUnits (2*L) (q-1) * denominator outside := by
  have mem := inside (List.mem_cons_self ..)
  exact Nat.lt_of_lt_of_le (strict_chain large inside steps)
    (twice_charge (Nat.sub_pos_of_lt (large q mem)) (Nat.le_refl _) mem)

theorem above_cutoff_strict {outside : List Nat} {q p k M : Nat} {later : List Nat}
    (large : ∀ t ∈ outside, 1 < t) (hq : 1 < q) (hk : 2 ≤ k) (big : M < k)
    (edge : p = k*q-1) (inside : p::later ⊆ outside) (steps : SupplierSteps p later) :
    mass (cost outside) (p::later) < ceilUnits (2*L) ((M+1)*(q-1)) * denominator outside :=
  Nat.lt_of_lt_of_le (strict_chain large inside steps)
    (twice_charge (Nat.mul_pos (Nat.succ_pos M) (Nat.sub_pos_of_lt hq))
      (cutoff_growth hq hk big edge) (inside (List.mem_cons_self ..)))

#print axioms ceil_cover
#print axioms root_charge
#print axioms unrestricted
#print axioms above_cutoff
#print axioms endpoint_slack
#print axioms unrestricted_strict
#print axioms above_cutoff_strict
end Support26407ChainGeometry
