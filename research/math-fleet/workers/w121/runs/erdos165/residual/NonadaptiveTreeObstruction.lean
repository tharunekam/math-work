import Mathlib

namespace Erdos165.NonadaptiveTreeObstruction

variable {V Q : Type*} [DecidableEq V] [DecidableEq Q]

/-- If all independent selections of sides cover a vertex, some label
contains that vertex on both sides. -/
theorem common_cover (C : Finset Q) (U : Finset V)
    (side : Q → Bool → Finset V)
    (hcover : ∀ t : Q → Bool, ∀ v ∈ U, ∃ c ∈ C, v ∈ side c (t c)) :
    ∀ v ∈ U, ∃ c ∈ C, v ∈ side c false ∧ v ∈ side c true := by
  intro v hv
  let t : Q → Bool := fun c => if v ∈ side c false then true else false
  obtain ⟨c,hc,hm⟩ := hcover t v hv
  by_cases h : v ∈ side c false
  · exact ⟨c,hc,h,by simpa [t,h] using hm⟩
  · exact False.elim (h (by simpa [t,h] using hm))

/-- A family of fewer labels than vertices whose every selection covers U
must have a label with two distinct common vertices. -/
theorem exists_common_pair (C : Finset Q) (U : Finset V)
    (side : Q → Bool → Finset V) (hlt : C.card < U.card)
    (hcover : ∀ t : Q → Bool, ∀ v ∈ U, ∃ c ∈ C, v ∈ side c (t c)) :
    ∃ c ∈ C, ∃ x ∈ U, ∃ y ∈ U, x ≠ y ∧
      x ∈ side c false ∧ x ∈ side c true ∧
      y ∈ side c false ∧ y ∈ side c true := by
  classical
  have hnU : U.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨u,hu⟩ := hnU
  let P (c : Q) := ∃ x ∈ U, x ∈ side c false ∧ x ∈ side c true
  let f (c : Q) : V := if h : P c then Classical.choose h else u
  by_contra hn
  have hs : U ⊆ C.image f := by
    intro x hx
    obtain ⟨c,hc,h0,h1⟩ := common_cover C U side hcover x hx
    have hp : P c := ⟨x,hx,h0,h1⟩
    have hf : f c = Classical.choose hp := by simp only [f,dif_pos hp]
    have hspec := Classical.choose_spec hp
    have heq : f c = x := by
      rw [hf]
      by_contra hne
      exact hn ⟨c,hc,Classical.choose hp,hspec.1,x,hx,hne,
        hspec.2.1,hspec.2.2,h0,h1⟩
    exact Finset.mem_image.mpr ⟨c,hc,heq⟩
  have hcard := Finset.card_le_card hs
  have him : (C.image f).card ≤ C.card := Finset.card_image_le
  omega

/-- Explicit projected example: p and q mixed, r unsplit. -/
def exampleSide (c : Fin 3) (b : Bool) : Finset (Fin 4) :=
  if c = 0 then (if b then {1,2,3} else {0,1,2})
  else if c = 1 then (if b then {1,2} else {0,3})
  else {0,1,3}

def labels (j : Fin 8) : Finset (Fin 3) :=
  Finset.univ.filter (fun c => (j.val / (2 ^ c.val)) % 2 = 1)

def exampleUnion (j : Fin 8) (a b : Bool) : Finset (Fin 4) :=
  (labels j).biUnion (fun c => exampleSide c (if c = 0 then a else b))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
/-- All nonempty label subfamilies and all simultaneous side choices. -/
theorem example_strict :
    ∀ (j : Fin 8) (a b : Bool), j.val ≠ 0 →
      (labels j).card + 1 ≤ (exampleUnion j a b).card := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
/-- Every possible common-pair move has a tight union in the
remaining labels containing both endpoints. -/
theorem example_no_safe_pair :
    ∀ (c : Fin 3) (x y : Fin 4), x ≠ y →
      x ∈ exampleSide c false → x ∈ exampleSide c true →
      y ∈ exampleSide c false → y ∈ exampleSide c true →
      ∃ (j : Fin 8) (a b : Bool), j.val ≠ 0 ∧ c ∉ labels j ∧
        x ∈ exampleUnion j a b ∧ y ∈ exampleUnion j a b ∧
        (exampleUnion j a b).card = (labels j).card + 1 := by decide

/-- Cardinal arithmetic for an unsafe contraction: a tight union containing
the merged pair drops one vertex without dropping any remaining label. -/
theorem tight_union_fails_after_merge (j t t' : ℕ)
    (ht : t = j + 1) (hmerge : t' + 1 = t) : ¬ j + 1 ≤ t' := by omega

end Erdos165.NonadaptiveTreeObstruction

#print axioms Erdos165.NonadaptiveTreeObstruction.common_cover
#print axioms Erdos165.NonadaptiveTreeObstruction.exists_common_pair
#print axioms Erdos165.NonadaptiveTreeObstruction.example_strict
#print axioms Erdos165.NonadaptiveTreeObstruction.example_no_safe_pair
#print axioms Erdos165.NonadaptiveTreeObstruction.tight_union_fails_after_merge
