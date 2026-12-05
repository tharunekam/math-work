import DyadicSwap

/-! The possible exponents of a fixed finite phase-swapped corridor are finite
or contain all sufficiently large integers. -/
namespace Rule30Corridor

theorem one_start_spectrum {V : Type} {E : V → V → Prop}
    (J : V → V) (sym : ∀u v, E u v → E (J u) (J v)) (u : V) (inv : J (J u)=u) :
    (∃M, ∀e, M≤e → ¬Walk E (2^e) u (J u)) ∨
    (∃M, ∀e, M≤e → Walk E (2^e) u (J u)) := by
  by_cases all : ∃M, ∀e, M≤e → Walk E (2^e) u (J u)
  · exact Or.inr all
  apply Or.inl
  by_cases any : ∃e, Walk E (2^e) u (J u)
  · obtain ⟨k,first⟩ := any
    refine ⟨k+1,?_⟩
    intro e ek second
    exact all ⟨e,dyadic_swap_tail J sym u inv (by omega) first second⟩
  · exact ⟨0,fun e _ h => any ⟨e,h⟩⟩

theorem finite_start_spectrum {V : Type} {E : V → V → Prop}
    (J : V → V) (sym : ∀u v, E u v → E (J u) (J v)) (inv : ∀u, J (J u)=u)
    (starts : List V) :
    (∃M, ∀e, M≤e → ∀u∈starts, ¬Walk E (2^e) u (J u)) ∨
    (∃u∈starts, ∃M, ∀e, M≤e → Walk E (2^e) u (J u)) := by
  induction starts with
  | nil =>
    exact Or.inl ⟨0,fun _ _ _ h => False.elim (List.not_mem_nil h)⟩
  | cons x xs ih =>
    rcases ih with ⟨A,tail⟩|⟨u,mem,witness⟩
    · rcases one_start_spectrum J sym x (inv x) with ⟨B,head⟩|hit
      · apply Or.inl
        refine ⟨max A B,?_⟩
        intro e he u member
        rcases List.mem_cons.mp member with eq|rest
        · subst u; exact head e (by omega)
        · exact tail e (by omega) u rest
      · exact Or.inr ⟨x,List.mem_cons_self,hit⟩
    · exact Or.inr ⟨u,List.mem_cons_of_mem _ mem,witness⟩

end Rule30Corridor
#print axioms Rule30Corridor.one_start_spectrum
#print axioms Rule30Corridor.finite_start_spectrum
