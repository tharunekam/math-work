import JointWitnessHall

/-!
Finite two-color interface peeling and Hall matching. Development draft:
the rectangle model is an explicit hypothesis in the graph-level theorem.
-/

namespace Erdos77InterfaceCore

variable {P : Type*}

def Available (F : Bool → Finset (Finset P)) (U : Finset P)
    (c : Bool) (p : P) : Prop :=
  ∃ K ∈ F c, K ⊆ U ∧ p ∈ K

noncomputable def peel (F : Bool → Finset (Finset P)) (U : Finset P) : Finset P := by
  classical
  exact U.filter (fun p => Available F U false p ∧ Available F U true p)

theorem mem_peel (F : Bool → Finset (Finset P)) (U : Finset P) (p : P) :
    p ∈ peel F U ↔ p ∈ U ∧ Available F U false p ∧ Available F U true p := by
  classical
  simp [peel]

theorem peel_subset (F : Bool → Finset (Finset P)) (U : Finset P) :
    peel F U ⊆ U :=
  fun p hp => ((mem_peel F U p).mp hp).1

noncomputable def extendPaint (F : Bool → Finset (Finset P)) (U : Finset P)
    (paint : P → Bool) : P → Bool := by
  classical
  exact fun p => if p ∈ peel F U then paint p
    else if Available F U true p then false else true

/-- A clause surviving the opposite-color choice on removed pairs is
entirely supported in the next round. -/
theorem surviving_clause_subset (F : Bool → Finset (Finset P)) (U : Finset P)
    (paint : P → Bool) (c : Bool) (K : Finset P)
    (hK : K ∈ F c) (hKU : K ⊆ U)
    (hmono : ∀ p ∈ K, extendPaint F U paint p = c) :
    K ⊆ peel F U := by
  classical
  intro p hp
  by_contra h
  have hval := hmono p hp
  have hav : Available F U c p := ⟨K, hK, hKU, hp⟩
  cases c with
  | false =>
    by_cases hr : Available F U true p
    · exact h ((mem_peel F U p).mpr ⟨hKU hp, hav, hr⟩)
    · simp [extendPaint, h, hr] at hval
  | true =>
    simp [extendPaint, h, hav] at hval

noncomputable def peelIter (F : Bool → Finset (Finset P)) :
    ℕ → Finset P → Finset P
  | 0, U => U
  | n+1, U => peelIter F n (peel F U)

theorem exists_paint_iter (F : Bool → Finset (Finset P)) (n : ℕ) (U : Finset P) :
    ∃ paint : P → Bool, ∀ c K, K ∈ F c → K ⊆ U →
      (∀ p ∈ K, paint p = c) → K ⊆ peelIter F n U := by
  classical
  induction n generalizing U with
  | zero =>
    refine ⟨fun _ => true, ?_⟩
    intro _ _ _ hKU _
    simpa only [peelIter] using hKU
  | succ n ih =>
    obtain ⟨paint, hpaint⟩ := ih (peel F U)
    refine ⟨extendPaint F U paint, ?_⟩
    intro c K hK hKU hmono
    have hQ := surviving_clause_subset F U paint c K hK hKU hmono
    have hmono' : ∀ p ∈ K, paint p = c := by
      intro p hp
      simpa [extendPaint, hQ hp] using hmono p hp
    simpa only [peelIter] using hpaint c K hK hQ hmono'

/-- At most the initial number of pairs many strict reductions are possible. -/
theorem peelIter_fixed (F : Bool → Finset (Finset P)) (n : ℕ) (U : Finset P)
    (hn : U.card ≤ n) : peel F (peelIter F n U) = peelIter F n U := by
  classical
  induction n generalizing U with
  | zero =>
    have hz : U = ∅ := Finset.card_eq_zero.mp (by omega)
    subst U
    change peel F (∅ : Finset P) = ∅
    exact Finset.eq_of_subset_of_card_le (peel_subset F ∅) (by simp)
  | succ n ih =>
    by_cases he : peel F U = U
    · have hi : ∀ m : ℕ, peelIter F m U = U := by
        intro m
        induction m with
        | zero => rfl
        | succ m hm => simp only [peelIter, he, hm]
      rw [hi (n+1)]
      exact he
    · have hlt : (peel F U).card < U.card := by
        by_contra! hn'
        exact he (Finset.eq_of_subset_of_card_le (peel_subset F U) hn')
      have hle : (peel F U).card ≤ n := by omega
      simpa only [peelIter] using ih (peel F U) hle

/-- Graph application with an exact rectangle representation of every
forbidden clique outside the prescribed near-pair relation. -/
theorem hall_after_peeling {V W : Type*}
    [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    (G : ((V × W) → Bool) → SimpleGraph (V ⊕ W)) (k n : ℕ)
    (F : Bool → Finset (Finset (V × W))) (U L : Finset (V × W))
    (hR : SimpleGraph.classicalRamsey k k ≤ Fintype.card V + 1)
    (hmodel : ∀ paint (K : Finset (V ⊕ W)),
      ((G paint).IsNClique k K ∨ (G paint)ᶜ.IsNClique k K) →
      (∃ v : V, ∃ w : W, (v,w) ∈ L ∧ Sum.inl v ∈ K ∧ Sum.inr w ∈ K) ∨
      (∃ c : Bool, ∃ B : Finset (V × W),
        B ∈ F c ∧ B ⊆ U ∧ B.Nonempty ∧
        (∀ p ∈ B, paint p = c) ∧
        (∀ p ∈ B, Sum.inl p.1 ∈ K ∧ Sum.inr p.2 ∈ K))) :
    ∃ f : W → V, Function.Injective f ∧
      ∀ w, (f w,w) ∈ L ∪ peelIter F n U := by
  classical
  obtain ⟨paint, hpaint⟩ := exists_paint_iter F n U
  let A (w : W) : Finset V :=
    Finset.univ.filter (fun v => (v,w) ∈ L ∪ peelIter F n U)
  have hcover : ∀ K : Finset (V ⊕ W),
      ((G paint).IsNClique k K ∨ (G paint)ᶜ.IsNClique k K) →
      ∃ w : W, Sum.inr w ∈ K ∧ ∃ v ∈ A w, Sum.inl v ∈ K := by
    intro K hK
    rcases hmodel paint K hK with ⟨v,w,hL,hv,hw⟩ | ⟨c,B,hB,hBU,hne,hm,he⟩
    · exact ⟨w,hw,v,by simp [A, hL],hv⟩
    · obtain ⟨p,hp⟩ := hne
      have hQ := hpaint c B hB hBU hm hp
      exact ⟨p.2,(he p hp).2,p.1,by simp [A, hQ],(he p hp).1⟩
  obtain ⟨f,hf,hA⟩ :=
    Erdos77JointWitnessHall.selected_witness_hall (G paint) k A hR hcover
  exact ⟨f,hf,fun w => (Finset.mem_filter.mp (hA w)).2⟩

end Erdos77InterfaceCore

#print axioms Erdos77InterfaceCore.mem_peel
#print axioms Erdos77InterfaceCore.peel_subset
#print axioms Erdos77InterfaceCore.surviving_clause_subset
#print axioms Erdos77InterfaceCore.exists_paint_iter
#print axioms Erdos77InterfaceCore.peelIter_fixed
#print axioms Erdos77InterfaceCore.hall_after_peeling
