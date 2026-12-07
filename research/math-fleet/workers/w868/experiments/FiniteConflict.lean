import Mathlib.Order.Filter.AtTopBot.Finset
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Image
import Mathlib.Data.Nat.Pairing
import Mathlib.Data.Finset.Card
import Mathlib.Tactic

namespace W868.FiniteConflict

open Filter

private theorem spare (d : ℕ) (u : Finset ℕ) (small : u.card ≤ d) :
    ∃ k : ℕ, k ≤ d ∧ k ∉ u := by
  by_contra! blocked
  have sub : Finset.range (d + 1) ⊆ u := by
    intro k hk
    exact blocked k (by have h := Finset.mem_range.mp hk; omega)
  have bound := Finset.card_le_card sub
  simp only [Finset.card_range] at bound
  omega

private theorem finite_list {V : Type*} [LinearOrder V]
    (out : V → Finset V) (later : ∀ x y, y ∈ out x → x < y) (s : Finset V) :
    ∃ c : V → ℕ, (∀ x, c x ≤ (out x).card) ∧
      ∀ x ∈ s, ∀ y ∈ s, y ∈ out x → c x ≠ c y := by
  classical
  induction s using Finset.strongInductionOn with
  | h s ih =>
    rcases s.eq_empty_or_nonempty with rfl | hn
    · exact ⟨fun _ => 0, fun _ => Nat.zero_le _, by simp⟩
    · let a := s.min' hn
      have ha : a ∈ s := s.min'_mem hn
      have least (x : V) (hx : x ∈ s) : a ≤ x := s.min'_le x hx
      obtain ⟨c, bounds, works⟩ := ih (s.erase a) (Finset.erase_ssubset ha)
      obtain ⟨k, ku, kh⟩ := spare (out a).card ((out a).image c) Finset.card_image_le
      let b (x : V) := if x = a then k else c x
      refine ⟨b, ?_, ?_⟩
      · intro x
        by_cases hx : x = a
        · subst x
          simpa [b] using ku
        · simpa [b, hx] using bounds x
      · intro x hx y hy edge
        have yn : y ≠ a := by
          intro eq
          exact (not_lt_of_ge (least x hx)) (eq ▸ later x y edge)
        by_cases xn : x = a
        · subst x
          have miss : k ≠ c y := by
            intro eq
            apply kh
            rw [eq]
            exact Finset.mem_image_of_mem c edge
          simpa [b, yn] using miss
        · have dont := works x (Finset.mem_erase.mpr ⟨xn,hx⟩) y
            (Finset.mem_erase.mpr ⟨yn,hy⟩) edge
          simpa [b, xn, yn] using dont

/-- Every locally finite list of strictly forward conflicts admits an
ordinary proper colouring, pointwise bounded by the length of the list. -/
theorem bounded_colouring {V : Type*} [LinearOrder V] (out : V → Finset V)
    (later : ∀ x y, y ∈ out x → x < y) :
    ∃ c : V → ℕ, (∀ x, c x ≤ (out x).card) ∧
      ∀ x y, y ∈ out x → c x ≠ c y := by
  classical
  choose f bound good using finite_list out later
  let U := Ultrafilter.of (atTop : Filter (Finset V))
  have hit (x : V) : ∀ᶠ s : Finset V in U, x ∈ s :=
    Ultrafilter.of_le _ (Filter.eventually_finset_mem_atTop x)
  have stable (x : V) : ∃ k : Fin ((out x).card + 1),
      ∀ᶠ s : Finset V in U, f s x = k.val := by
    apply (Ultrafilter.eventually_exists_iff (f := U)).mp
    exact Filter.Eventually.of_forall fun s => ⟨⟨f s x, Nat.lt_succ_of_le (bound s x)⟩,rfl⟩
  choose c hc using stable
  refine ⟨fun x => (c x).val, fun x => Nat.le_of_lt_succ (c x).isLt, ?_⟩
  intro x y edge eq
  obtain ⟨s, hxy, sc⟩ := (((hit x).and (hit y)).and ((hc x).and (hc y))).exists
  exact good s x hxy.1 y hxy.2 edge (sc.1.trans (eq.trans sc.2.symm))


/-- A loopless orientation with only finitely many outgoing neighbours at each
vertex is countably colourable, without a global bound on these degrees. -/
theorem finite_conflicts {V : Type*} [LinearOrder V] (out : V → Finset V)
    (noLoop : ∀ x, x ∉ out x) :
    ∃ c : V → ℕ, ∀ x y, y ∈ out x → c x ≠ c y := by
  classical
  let up (x : V) := (out x).filter fun y => x < y
  let dn (x : V) := (out x).filter fun y => y < x
  obtain ⟨a, _, ha⟩ := bounded_colouring up
    (fun _ _ h => (Finset.mem_filter.mp h).2)
  have back (x y : Vᵒᵈ) (h : y ∈ dn x) : x < y :=
    (Finset.mem_filter.mp h).2
  obtain ⟨b, _, hb⟩ := bounded_colouring (V := Vᵒᵈ) dn back
  refine ⟨fun x => Nat.pair (a x) (b x), ?_⟩
  intro x y edge same
  have eq : (a x, b x) = (a y, b y) := by
    simpa only [Nat.unpair_pair] using congrArg Nat.unpair same
  rcases lt_trichotomy x y with hl | h | hr
  · exact ha x y (Finset.mem_filter.mpr ⟨edge,hl⟩) (congrArg Prod.fst eq)
  · subst y
    exact noLoop x edge
  · exact hb x y (Finset.mem_filter.mpr ⟨edge,hr⟩) (congrArg Prod.snd eq)

end W868.FiniteConflict

#print axioms W868.FiniteConflict.bounded_colouring

#print axioms W868.FiniteConflict.finite_conflicts
