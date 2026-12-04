import InterfaceCore

namespace Erdos77ShortCore

open Erdos77InterfaceCore

variable {P : Type*}

theorem peelIter_subset (F : Bool → Finset (Finset P)) (n : ℕ) (U : Finset P) :
    peelIter F n U ⊆ U := by
  induction n generalizing U with
  | zero => exact fun _ hp => hp
  | succ n ih =>
    intro p hp
    exact peel_subset F U (ih (peel F U) hp)

theorem exists_paint_iter_extend (F : Bool → Finset (Finset P)) (n : ℕ)
    (U : Finset P) (paint : P → Bool) :
    ∃ lift : P → Bool,
      (∀ p ∈ peelIter F n U, lift p = paint p) ∧
      (∀ c K, K ∈ F c → K ⊆ U →
        (∀ p ∈ K, lift p = c) → K ⊆ peelIter F n U) := by
  classical
  induction n generalizing U with
  | zero =>
    refine ⟨paint, fun _ _ => rfl, ?_⟩
    intro _ _ _ hKU _
    simpa only [peelIter] using hKU
  | succ n ih =>
    obtain ⟨lift, hagree, hsurv⟩ := ih (peel F U)
    refine ⟨extendPaint F U lift, ?_, ?_⟩
    · intro p hp
      have hp' : p ∈ peel F U := peelIter_subset F n (peel F U) hp
      simpa [extendPaint, hp'] using hagree p hp
    · intro c K hK hKU hmono
      have hQ := surviving_clause_subset F U lift c K hK hKU hmono
      have hm : ∀ p ∈ K, lift p = c := by
        intro p hp
        simpa [extendPaint, hQ hp] using hmono p hp
      simpa only [peelIter] using hsurv c K hK hQ hm

theorem hall_after_core_exception {V W : Type*}
    [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    (G : ((V × W) → Bool) → SimpleGraph (V ⊕ W)) (k n : ℕ)
    (F : Bool → Finset (Finset (V × W))) (U L M : Finset (V × W))
    (paint : (V × W) → Bool)
    (hR : SimpleGraph.classicalRamsey k k ≤ Fintype.card V + 1)
    (hmodel : ∀ lift (K : Finset (V ⊕ W)),
      ((G lift).IsNClique k K ∨ (G lift)ᶜ.IsNClique k K) →
      (∃ v : V, ∃ w : W, (v,w) ∈ L ∧ Sum.inl v ∈ K ∧ Sum.inr w ∈ K) ∨
      (∃ c : Bool, ∃ B : Finset (V × W),
        B ∈ F c ∧ B ⊆ U ∧ B.Nonempty ∧
        (∀ p ∈ B, lift p = c) ∧
        (∀ p ∈ B, Sum.inl p.1 ∈ K ∧ Sum.inr p.2 ∈ K)))
    (hsafe : ∀ c B, B ∈ F c → B ⊆ peelIter F n U → B.Nonempty →
      (∀ p ∈ B, paint p = c) → ∃ p ∈ B, p ∈ M) :
    ∃ f : W → V, Function.Injective f ∧ ∀ w, (f w,w) ∈ L ∪ M := by
  classical
  obtain ⟨lift, hagree, hsurv⟩ := exists_paint_iter_extend F n U paint
  let A (w : W) : Finset V :=
    Finset.univ.filter (fun v => (v,w) ∈ L ∪ M)
  have hcover : ∀ K : Finset (V ⊕ W),
      ((G lift).IsNClique k K ∨ (G lift)ᶜ.IsNClique k K) →
      ∃ w : W, Sum.inr w ∈ K ∧ ∃ v ∈ A w, Sum.inl v ∈ K := by
    intro K hK
    rcases hmodel lift K hK with ⟨v,w,hL,hv,hw⟩ | ⟨c,B,hB,hBU,hne,hm,he⟩
    · exact ⟨w,hw,v,by simp [A, hL],hv⟩
    · have hQ := hsurv c B hB hBU hm
      have hmono : ∀ p ∈ B, paint p = c := by
        intro p hp
        rw [← hagree p (hQ hp)]
        exact hm p hp
      obtain ⟨p,hp,hM⟩ := hsafe c B hB hQ hne hmono
      exact ⟨p.2,(he p hp).2,p.1,by simp [A, hM],(he p hp).1⟩
  obtain ⟨f,hf,hA⟩ :=
    Erdos77JointWitnessHall.selected_witness_hall (G lift) k A hR hcover
  exact ⟨f,hf,fun w => (Finset.mem_filter.mp (hA w)).2⟩

/-- Each unit or binary monochromatic prohibition yields a pair of
contrapositive implications between signed literals. -/
def ShortImp (F : Bool → P → P → Prop) (a b : P × Bool) : Prop :=
  (F a.2 a.1 b.1 ∨ F a.2 b.1 a.1) ∧ b.2 = !a.2

theorem short_implication_sound (F : Bool → P → P → Prop) (paint : P → Bool)
    (hsafe : ∀ c p q, F c p q → ¬ (paint p = c ∧ paint q = c))
    {a b : P × Bool} (himp : ShortImp F a b) (ha : paint a.1 = a.2) :
    paint b.1 = b.2 := by
  rcases himp with ⟨hF,hb⟩
  have hn : paint b.1 ≠ a.2 := by
    intro h
    rcases hF with hF | hF
    · exact hsafe _ _ _ hF ⟨ha,h⟩
    · exact hsafe _ _ _ hF ⟨h,ha⟩
  rw [hb]
  cases hc : a.2 <;> cases hd : paint b.1 <;> simp_all

inductive ImpPath (F : Bool → P → P → Prop) : P × Bool → P × Bool → Prop where
  | refl (a) : ImpPath F a a
  | step {a b d} : ShortImp F a b → ImpPath F b d → ImpPath F a d

theorem short_path_sound (F : Bool → P → P → Prop) (paint : P → Bool)
    (hsafe : ∀ c p q, F c p q → ¬ (paint p = c ∧ paint q = c))
    {a b : P × Bool} (hpath : ImpPath F a b) :
    paint a.1 = a.2 → paint b.1 = b.2 := by
  induction hpath with
  | refl => exact id
  | step hab _ ih =>
    exact fun ha => ih (short_implication_sound F paint hsafe hab ha)

theorem no_short_paint_of_opposite_paths (F : Bool → P → P → Prop)
    (paint : P → Bool) (p : P)
    (hf : ImpPath F (p,false) (p,true))
    (ht : ImpPath F (p,true) (p,false)) :
    ¬ (∀ c x y, F c x y → ¬ (paint x = c ∧ paint y = c)) := by
  intro hs
  cases hp : paint p with
  | false =>
    have h := short_path_sound F paint hs hf hp
    simp [hp] at h
  | true =>
    have h := short_path_sound F paint hs ht hp
    simp [hp] at h

end Erdos77ShortCore

#print axioms Erdos77ShortCore.peelIter_subset
#print axioms Erdos77ShortCore.exists_paint_iter_extend
#print axioms Erdos77ShortCore.hall_after_core_exception
#print axioms Erdos77ShortCore.short_implication_sound
#print axioms Erdos77ShortCore.short_path_sound
#print axioms Erdos77ShortCore.no_short_paint_of_opposite_paths
