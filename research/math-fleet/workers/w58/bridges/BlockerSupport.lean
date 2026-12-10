import EndpointHybrid

/-! Canonical blocker geometry: distinct transverse blockers force
distinct deleted-support vertices outside the edge being inserted. -/

open SimpleGraph Finset
open scoped Classical
open OMA.R_Erdos86_erdos_86_R2
open MathFleet.W58.AlternatingLayers
open MathFleet.W58.EndpointHybrid

namespace MathFleet.W58.BlockerSupport

variable {n : ℕ}

def Blocker (G : SimpleGraph (Cube n)) (v : Cube n) (i j : Fin n) : Prop :=
  i ≠ j ∧
  G.Adj (flip v j) (flip (flip v j) i) ∧
  G.Adj v (flip v j) ∧
  G.Adj (flip v i) (flip (flip v i) j)

def witness (v : Cube n) (i j : Fin n) (b : Bool) : Cube n :=
  if b then flip (flip v j) i else flip v j

theorem witness_apply (v : Cube n) (i j : Fin n) (b : Bool) (a : Fin n)
    (ha : a ≠ i) :
    witness v i j b a = if a = j then !v a else v a := by
  cases b
  · by_cases h : a = j <;> simp [witness, AlternatingLayers.flip, h]
  · by_cases h : a = j
    · subst a
      simp [witness, AlternatingLayers.flip, ha]
    · simp [witness, AlternatingLayers.flip, ha, h]

theorem witness_injective (v : Cube n) (i : Fin n) (b : Fin n → Bool) :
    Function.Injective (fun j => witness v i j (b j)) := by
  intro j k he
  by_contra hjk
  by_cases hji : j = i
  · have hki : k ≠ i := fun h => hjk (hji.trans h.symm)
    have hh := congrFun he k
    change witness v i j (b j) k = witness v i k (b k) k at hh
    rw [witness_apply v i j (b j) k hki, witness_apply v i k (b k) k hki,
      if_neg (fun h => hjk h.symm), if_pos rfl] at hh
    cases h : v k <;> simp_all
  · have hh := congrFun he j
    change witness v i j (b j) j = witness v i k (b k) j at hh
    rw [witness_apply v i j (b j) j hji, witness_apply v i k (b k) j hji,
      if_pos rfl, if_neg hjk] at hh
    cases h : v j <;> simp_all

theorem blocker_hit (G H : SimpleGraph (Cube n)) (v : Cube n) (i j : Fin n)
    (hb : Blocker G v i j) (hf : ¬ cycleGraph 4 ⊑ H)
    (ha : H.Adj v (flip v i)) :
    (∃ y, G.Adj (flip v j) y ∧ ¬ H.Adj (flip v j) y) ∨
    (∃ y, G.Adj (flip (flip v j) i) y ∧ ¬ H.Adj (flip (flip v j) i) y) := by
  rcases hb with ⟨hne, hopp, hleft, hright⟩
  by_cases hl : H.Adj v (flip v j)
  · by_cases ho : H.Adj (flip v j) (flip (flip v j) i)
    · have hr : ¬ H.Adj (flip v i) (flip (flip v i) j) := by
        intro h
        exact no_full_pair H hf v hne ⟨⟨ha, ho⟩, hl, h⟩
      right
      refine ⟨flip v i, ?_, ?_⟩
      · have hc : flip (flip v i) j = flip (flip v j) i := flip_comm v hne
        exact (congrArg (fun z => G.Adj z (flip v i)) hc).mp hright.symm
      · intro h
        have hc : flip (flip v i) j = flip (flip v j) i := flip_comm v hne
        exact hr ((congrArg (fun z => H.Adj (flip v i) z) hc).mpr h.symm)
    · exact Or.inl ⟨flip (flip v j) i, hopp, ho⟩
  · exact Or.inl ⟨v, hleft.symm, fun h => hl h.symm⟩

/-- Every transverse blocker needs a distinct endpoint of a deleted edge.
The finite set D may be the full repair support, or only its deletion support. -/
theorem blocker_support_card (G H : SimpleGraph (Cube n)) (v : Cube n)
    (i : Fin n) (S : Finset (Fin n)) (D : Finset (Cube n))
    (hS : ∀ j ∈ S, Blocker G v i j)
    (hD : ∀ x y, G.Adj x y → ¬ H.Adj x y → x ∈ D)
    (hf : ¬ cycleGraph 4 ⊑ H) (ha : H.Adj v (flip v i)) :
    S.card ≤ D.card := by
  classical
  let b : Fin n → Bool := fun j =>
    if ∃ y, G.Adj (flip v j) y ∧ ¬ H.Adj (flip v j) y then false else true
  let f : Fin n → Cube n := fun j => witness v i j (b j)
  have hi : Function.Injective f := witness_injective v i b
  have hs : S.image f ⊆ D := by
    intro x hx
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx
    have hh := blocker_hit G H v i j (hS j hj) hf ha
    by_cases hl : ∃ y, G.Adj (flip v j) y ∧ ¬ H.Adj (flip v j) y
    · have hm : flip v j ∈ D := by
        obtain ⟨y, hg, hn⟩ := hl
        exact hD (flip v j) y hg hn
      have hb : b j = false := if_pos hl
      change witness v i j (b j) ∈ D
      rw [hb]
      exact hm
    · obtain ⟨y, hg, hn⟩ := hh.resolve_left hl
      have hm := hD (flip (flip v j) i) y hg hn
      have hb : b j = true := if_neg hl
      change witness v i j (b j) ∈ D
      rw [hb]
      exact hm
  calc
    S.card = (S.image f).card := (Finset.card_image_of_injective S hi).symm
    _ ≤ D.card := Finset.card_le_card hs

#print axioms witness_apply
#print axioms witness_injective
#print axioms blocker_hit
#print axioms blocker_support_card

end MathFleet.W58.BlockerSupport
