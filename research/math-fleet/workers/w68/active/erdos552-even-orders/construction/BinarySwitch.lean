import AffineHost
import Mathlib.Algebra.CharP.Two
import Mathlib.Combinatorics.SimpleGraph.Finite

/-! The reciprocal matching identity and its exact graph-degree switch. -/

namespace W68BinarySwitch

open SimpleGraph W68AffineHost

section Field

variable {F : Type*} [Field F] [CharP F 2]

def partner (x : F) := 1 + (x + 1)⁻¹

theorem partner_add_one (x : F) : partner x + 1 = (x + 1)⁻¹ := by
  calc
    _ = (1 + 1 : F) + (x + 1)⁻¹ := by unfold partner; ring
    _ = _ := by rw [CharTwo.add_self_eq_zero, zero_add]

theorem partner_involutive : Function.Involutive (partner : F → F) := by
  intro x
  change 1 + (partner x + 1)⁻¹ = x
  rw [partner_add_one, inv_inv, add_comm x 1, CharTwo.add_cancel_left]

theorem partner_product {x : F} (hx : x ≠ 1) : x * partner x = x + partner x := by
  have hx' : x + 1 ≠ 0 := fun h => hx (CharTwo.add_eq_zero.mp h)
  have h : (x + 1) * (partner x + 1) = 1 := by
    rw [partner_add_one, mul_inv_cancel₀ hx']
  have hz : x * partner x + (x + partner x) = 0 := by linear_combination h
  exact CharTwo.add_eq_zero.mp hz

theorem partner_fixed {x : F} (hx : x ≠ 1) (h : partner x = x) : x = 0 := by
  have hh := partner_product hx
  rw [h, CharTwo.add_self_eq_zero] at hh
  exact (mul_eq_zero.mp hh).elim id id

/-- For every label, the two endpoints of the removed edge and the new
vertex are pairwise incident in the affine host. -/
theorem switch_incidence {x : F} (hx : x ≠ 1) (y : F) :
    Inc (.point x (x + y)) (.point (partner x) (partner x + y)) ∧
    Inc (.point 1 y) (.point x (x + y)) ∧
    Inc (.point 1 y) (.point (partner x) (partner x + y)) := by
  have spoke (b : F) : y + (b + y) = 1 * b := by
    rw [add_left_comm, CharTwo.add_self_eq_zero, add_zero, one_mul]
  refine ⟨?_, spoke x, spoke (partner x)⟩
  change x + y + (partner x + y) = x * partner x
  calc
    _ = (x + partner x) + (y + y) := by ring
    _ = _ := by rw [CharTwo.add_self_eq_zero, add_zero, partner_product hx]

end Field

section Augment

variable {V : Type*} {G : SimpleGraph V}

/-- A matching on a designated finite set of old vertices. The partner
function may be arbitrary away from the matching. -/
structure MatchingData (G : SimpleGraph V) where
  endpoints : Finset V
  mate : V → V
  closed : ∀ v ∈ endpoints, mate v ∈ endpoints
  invol : ∀ v ∈ endpoints, mate (mate v) = v
  edge : ∀ v ∈ endpoints, G.Adj v (mate v)

def switchedAdj (D : MatchingData G) : Option V → Option V → Prop
  | none, none => False
  | none, some v => v ∈ D.endpoints
  | some v, none => v ∈ D.endpoints
  | some v, some w => G.Adj v w ∧ (v ∈ D.endpoints → w ≠ D.mate v)

def augment (D : MatchingData G) : SimpleGraph (Option V) where
  Adj := switchedAdj D
  symm.symm a b h := by
    cases a with
    | none => cases b <;> exact h
    | some v =>
      cases b with
      | none => exact h
      | some w =>
        refine ⟨G.adj_symm h.1, ?_⟩
        intro hw hv
        have hmem : v ∈ D.endpoints := by rw [hv]; exact D.closed w hw
        exact h.2 hmem (by rw [hv, D.invol w hw])
  loopless.irrefl a h := by
    cases a with
    | none => exact h
    | some v => exact G.irrefl h.1

variable [Fintype V] [DecidableEq V] [DecidableRel G.Adj]

instance (D : MatchingData G) : DecidableRel (augment D).Adj := by
  intro a b
  cases a <;> cases b <;> unfold augment <;> dsimp [switchedAdj] <;> infer_instance

private theorem neighbors_new (D : MatchingData G) :
    (augment D).neighborFinset none = D.endpoints.image some := by
  ext w
  cases w <;> simp [mem_neighborFinset, Finset.mem_image, augment, switchedAdj]

private theorem neighbors_unchanged (D : MatchingData G) {v : V} (hv : v ∉ D.endpoints) :
    (augment D).neighborFinset (some v) = (G.neighborFinset v).image some := by
  ext w
  cases w <;> simp [mem_neighborFinset, Finset.mem_image, augment, switchedAdj, hv]

private theorem neighbors_switched (D : MatchingData G) {v : V} (hv : v ∈ D.endpoints) :
    (augment D).neighborFinset (some v) =
      insert none (((G.neighborFinset v).erase (D.mate v)).image some) := by
  ext w
  cases w <;> simp [mem_neighborFinset, Finset.mem_image, augment, switchedAdj, hv, and_comm]

theorem degree_new (D : MatchingData G) : (augment D).degree none = D.endpoints.card := by
  rw [← card_neighborFinset_eq_degree, neighbors_new, Finset.card_image_of_injective]
  exact fun _ _ h => Option.some.inj h

theorem degree_old (D : MatchingData G) (v : V) : (augment D).degree (some v) = G.degree v := by
  rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
  have hinj : Function.Injective (@some V) := fun _ _ h => Option.some.inj h
  by_cases hv : v ∈ D.endpoints
  · rw [neighbors_switched D hv, Finset.card_insert_of_notMem (by simp),
      Finset.card_image_of_injective _ hinj, Finset.card_erase_add_one]
    exact (G.mem_neighborFinset _ _).mpr (D.edge v hv)
  · rw [neighbors_unchanged D hv, Finset.card_image_of_injective _ hinj]

theorem augment_regular (D : MatchingData G) {k : ℕ}
    (hG : ∀ v, G.degree v = k) (hsize : D.endpoints.card = k) :
    ∀ v, (augment D).degree v = k
  | none => (degree_new D).trans hsize
  | some v => (degree_old D v).trans (hG v)

/-- Inserting a fresh host vertex preserves the affine embedding as soon
as its new spokes are actual host edges. -/
theorem augment_c4_free (D : MatchingData G) {F : Type*} [Field F]
    (e : V ↪ Vertex F) (p : Vertex F) (fresh : ∀ v, p ≠ e v)
    (oldEdges : ∀ {v w}, G.Adj v w → (host F).Adj (e v) (e w))
    (spokes : ∀ v ∈ D.endpoints, (host F).Adj p (e v)) :
    ¬ (cycleGraph 4).IsContained (augment D) := by
  let extend : Option V → Vertex F
    | none => p
    | some v => e v
  have hinj : Function.Injective extend := by
    intro a b h
    cases a with
    | none =>
      cases b with
      | none => rfl
      | some w => exact False.elim (fresh w h)
    | some v =>
      cases b with
      | none => exact False.elim (fresh v h.symm)
      | some w => exact congrArg some (e.injective h)
  apply c4_free_of_map (augment D) ⟨extend, hinj⟩
  intro a b h
  cases a with
  | none =>
    cases b with
    | none => exact False.elim h
    | some w => exact spokes w h
  | some v =>
    cases b with
    | none => exact (spokes v h).symm
    | some w => exact oldEdges h.1

end Augment

#print axioms W68BinarySwitch.partner_involutive
#print axioms W68BinarySwitch.partner_product
#print axioms W68BinarySwitch.partner_fixed
#print axioms W68BinarySwitch.switch_incidence
#print axioms W68BinarySwitch.degree_new
#print axioms W68BinarySwitch.degree_old
#print axioms W68BinarySwitch.augment_regular
#print axioms W68BinarySwitch.augment_c4_free

end W68BinarySwitch
