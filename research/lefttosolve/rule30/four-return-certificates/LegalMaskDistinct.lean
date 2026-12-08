prelude
import LegalMaskCount

namespace Rule30MaskCount

open Rule30Control (Support)

private theorem map_distinct {α β : Type} (f : α → β) (inj : ∀ a b, f a=f b → a=b) :
    ∀ l : List α, l.Nodup → (l.map f).Nodup
  | [],_ => .nil
  | a::l,.cons h ht => by
    constructor
    · intro z hz eq
      obtain ⟨b,hb,he⟩ := List.mem_map.mp hz
      exact h b hb (inj _ _ (eq.trans he.symm))
    · exact map_distinct f inj l ht

private theorem append_distinct {α : Type} : ∀ (l r : List α), l.Nodup → r.Nodup →
    (∀ z, z∈l → z∈r → False) → (l++r).Nodup
  | [],_,_,hr,_ => hr
  | a::l,r,.cons hp ht,hr,sep => by
    constructor
    · intro z hz
      rcases List.mem_append.mp hz with left|right
      · exact hp z left
      · intro eq; subst z; exact sep a (.head _) right
    · exact append_distinct l r ht hr (fun z he => sep z (.tail _ he))

private theorem disjoint_prefixes (l r : List Support) (g : Support → Support) :
    ∀ z, z∈l.map (List.cons false) → z∈r.map (fun s => true::g s) → False := by
  intro z h1 h2
  obtain ⟨u,_,rfl⟩ := List.mem_map.mp h1
  obtain ⟨v,_,h⟩ := List.mem_map.mp h2
  cases h

theorem all_distinct : ∀ n, (allMasks n).Nodup
  | 0 => by decide
  | n+1 => append_distinct _ _
      (map_distinct _ (fun _ _ eq => List.cons.inj eq |>.2) _ (all_distinct n))
      (map_distinct _ (fun _ _ eq => List.cons.inj eq |>.2) _ (all_distinct n))
      (disjoint_prefixes _ _ id)

theorem legal_distinct : ∀ n, (legalMasks n).Nodup
  | 0 => by decide
  | 1 => by decide
  | n+2 => append_distinct _ _
      (map_distinct _ (fun _ _ eq => List.cons.inj eq |>.2) _ (all_distinct (n+1)))
      (map_distinct _ (fun _ _ eq => List.cons.inj (List.cons.inj eq).2 |>.2) _ (legal_distinct n))
      (disjoint_prefixes _ _ (List.cons false))

#print axioms all_distinct
#print axioms legal_distinct

end Rule30MaskCount
