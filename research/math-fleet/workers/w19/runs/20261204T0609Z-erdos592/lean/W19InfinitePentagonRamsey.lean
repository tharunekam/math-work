/- SPDX-License-Identifier: Apache-2.0
A single countably infinite induced graph in each full countergraph suborder.
-/
import W19OrderedFinitePatterns
namespace W19InfinitePentagonRamsey
open Ordinal Set
universe u
noncomputable section

def cycles : SimpleGraph (ℕ × Fin 5) where
  Adj x y := x.1=y.1 ∧ (SimpleGraph.cycleGraph 5).Adj x.2 y.2
  symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.2.ne rfl⟩

theorem embed {V : Type u} [LinearOrder V] [WellFoundedLT V] [Countable V] [Nonempty V]
    {γ : Ordinal.{u}} (nz : γ≠0) (hV : typeLT V=ω^(ω^γ))
    (G : SimpleGraph V) (free : G.CliqueFree 3) (S : Set V) (full : typeLT S=typeLT V)
    (no : ∀ I⊆S,G.IsIndepSet I → typeLT I≠typeLT V) (floor : ℕ→V) :
    ∃ e : cycles ↪g G,Set.range e⊆S ∧
      (∀ n x,floor n<e (n,x)) ∧ ∀ i j,i<j → ∀ x y,e (i,x)<e (j,y) := by
  classical
  obtain ⟨p,loc,pair⟩ := W19OrderedFinitePatterns.pentagons nz hV G free S full no floor
  let f (q : ℕ × Fin 5) := p q.1 q.2
  have inject : Function.Injective f := by
    rintro ⟨i,x⟩ ⟨j,y⟩ eq
    rcases lt_trichotomy i j with lt|rfl|gt
    · exact ((pair _ _ lt x y).1.ne eq).elim
    · exact congrArg (Prod.mk i) ((p i).injective eq)
    · exact ((pair _ _ gt y x).1.ne eq.symm).elim
  have rel (x y : ℕ × Fin 5) : G.Adj (f x) (f y) ↔ cycles.Adj x y := by
    rcases x with ⟨i,x⟩
    rcases y with ⟨j,y⟩
    change G.Adj (p i x) (p j y) ↔ i=j ∧ _
    rcases lt_trichotomy i j with lt|rfl|gt
    · exact iff_of_false (pair i j lt x y).2 (fun h => lt.ne h.1)
    · simp
    · exact iff_of_false (fun h => (pair j i gt y x).2 h.symm) (fun h => gt.ne h.1.symm)
  let e : cycles ↪g G := ⟨⟨f,inject⟩,rel _ _⟩
  refine ⟨e,?_,fun n x => (loc n).2 x,fun i j h x y => (pair i j h x y).1⟩
  rintro v ⟨⟨n,x⟩,rfl⟩
  exact (loc n).1 ⟨x,rfl⟩

theorem alternative (γ : Ordinal.{u}) (hc : γ.card≤Cardinal.aleph0) (nz : γ≠0)
    (G : SimpleGraph (ω^(ω^γ)).ToType) (tri : G.CliqueFree 3) (S : Set (ω^(ω^γ)).ToType)
    (full : typeLT S=ω^(ω^γ)) (floor : ℕ→(ω^(ω^γ)).ToType) :
    (∃ I⊆S,G.IsIndepSet I ∧ typeLT I=ω^(ω^γ)) ∨
    ∃ e : cycles ↪g G,Set.range e⊆S ∧
      (∀ n x,floor n<e (n,x)) ∧ ∀ i j,i<j → ∀ x y,e (i,x)<e (j,y) := by
  classical
  by_cases yes : ∃ I⊆S,G.IsIndepSet I ∧ typeLT I=ω^(ω^γ)
  · exact Or.inl yes
  push Not at yes
  let α := (ω : Ordinal.{u})^(ω^γ)
  have c : α.card≤Cardinal.aleph0 := (W19OrdinalFrontier.countable_omega_power_iff _).mpr
    ((W19OrdinalFrontier.countable_omega_power_iff _).mpr hc)
  have : Countable α.ToType := Cardinal.mk_le_aleph0_iff.mp (by simpa using c)
  have : Nonempty α.ToType := (type_ne_zero_iff_nonempty (r := LT.lt)).mp
    (by rw [type_toType]; exact opow_ne_zero _ omega0_ne_zero)
  exact Or.inr (embed nz (type_toType α) G tri S (full.trans (type_toType α).symm)
    (fun I sub ind eq => yes I sub ind (eq.trans (type_toType α))) floor)

end
end W19InfinitePentagonRamsey
