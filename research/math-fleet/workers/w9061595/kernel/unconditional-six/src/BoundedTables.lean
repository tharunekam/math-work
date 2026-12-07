import TableCompletion
namespace EFL11.CodeBridge
open EFL11.Cyclic EFL11.PaletteCheck E19Enum

theorem card_relabel (p : Point ≃ Point) (P : Finset Block) :
    (relabel p P).card = P.card := Finset.card_image_of_injective _ (rename_injective p)

def seenThrough (limit : Nat) (tab : Nat → Array State) (P : Finset Block) : Prop :=
  limit < P.card ∨ ∃ (j : Nat) (s : State), (tab P.card)[j]? = some s ∧
    (∀ i ∈ s, i < 165) ∧ decodeState s = P

/-- A finite initial segment of the same table gives unconditional proofs
for every family with at most that many triple blocks. -/
theorem bounded_tables (limit : Nat) (tab : Nat → Array State)
    (root : (tab 0)[0]? = some [])
    (closed : ∀ (d j : Nat) (s : State), d < limit → (tab d)[j]? = some s →
      ∀ i, allowed s i = true → ∃ (p : List Nat) (t : Nat),
        permutationOK p = true ∧ (tab (d+1))[t]? = some (orderedImage p (i::s)))
    (colors : ∀ (d j : Nat) (s : State), d ≤ limit → (tab d)[j]? = some s →
      hasPalette (decodeState s)) (P : Finset Block) (ok : packing P) (size : P.card ≤ limit) :
    hasPalette P := by
  classical
  have step : ∀ Q, seenThrough limit tab Q → ∀ E, E ∉ Q → packing (insert E Q) →
      ∃ p : Point ≃ Point, seenThrough limit tab (relabel p (insert E Q)) := by
    intro Q mark E absent good
    have inc : (insert E Q).card = Q.card + 1 := Finset.card_insert_of_notMem absent
    by_cases aboveLimit : limit < (insert E Q).card
    · exact ⟨Equiv.refl _,Or.inl (by rwa [card_relabel])⟩
    have below : Q.card < limit := by omega
    rcases mark with hn | ⟨j,s,row,bounds,eq⟩
    · omega
    subst Q
    obtain ⟨i,hi,decode⟩ := encode_block (good.1 E (by simp))
    have compatible : ∀ F ∈ decodeState s, (F ∩ decodeBlock i).card ≤ 1 := by
      intro F hF;rw [decode]
      exact good.2 F (Finset.mem_insert_of_mem hF) E (Finset.mem_insert_self E _)
        (fun eq => absent (eq ▸ hF))
    obtain ⟨ls,t,perm,eNext⟩ := closed _ j s below row i (allowed_from_disjoint hi bounds compatible)
    obtain ⟨p,hp⟩ := permutation_exists ls perm
    have goodBound : ∀ l ∈ i::s, l < 165 := by
      intro l hl;rcases List.mem_cons.mp hl with rfl | h
      · exact hi
      · exact bounds l h
    obtain ⟨ib,ie⟩ := decode_list_image ls p hp (i::s) goodBound
    refine ⟨p,Or.inr ⟨t,_,?_,ib,?_⟩⟩
    · simpa only [card_relabel,inc] using eNext
    · simpa only [decode_cons,decode] using ie
  have empty : seenThrough limit tab ∅ := Or.inr ⟨0,[],root,by simp,by simp [decodeState,system]⟩
  obtain ⟨p,hclass⟩ := orbit_cover _ empty step P ok
  apply palette_pullback p P
  have bounded : (relabel p P).card ≤ limit := by simpa [card_relabel] using size
  rcases hclass with bad | ⟨j,s,entry,_,eq⟩
  · omega
  · exact eq ▸ colors _ j s bounded entry

#print axioms bounded_tables
end EFL11.CodeBridge
