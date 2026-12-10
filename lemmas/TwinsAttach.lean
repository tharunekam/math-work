import TwinsNormalize
import TwinsMatching

/-! # Attach the remaining fourth-level vertices by independent relabelings -/
namespace Cage70.Twins

open Finset Erdos64Cage35 Cage70.Geometry Cage70.Geometry.RootDistance Cage70.PerfectStrip

variable {b : Bool} {R : Inc}

theorem attach (h : ValidInc 35 R) (t : Trees b R)
    (A : Bool → Fin 12 → Finset V)
    (sp : ∀ s i x, x ∈ A s i → fresh b x)
    (dis : ∀ s i j x, x ∈ A s i → x ∈ A s j → i = j)
    (cap : ∀ s i, (A s i).card ≤ (univ.filter fun x => Down b R s i x ∧ fresh b x).card) :
    ∃ r : Perms, (∀ s x, ¬ fresh b x → r s x = x) ∧
      ∀ s i x, x ∈ A s i → Down b R s i (r s x) := by
  classical
  let B (s : Bool) (i : Fin 12) := univ.filter fun x => Down b R s i x ∧ fresh b x
  have embed (s : Bool) (i : Fin 12) : Nonempty (↥(A s i) ↪ ↥(B s i)) := by
    apply Function.Embedding.nonempty_of_card_le
    rw [Fintype.card_coe, Fintype.card_coe]
    exact cap s i
  let f (s : Bool) (i : Fin 12) := Classical.choice (embed s i)
  have props (s : Bool) (i : Fin 12) (x : ↥(A s i)) :
      Down b R s i (f s i x).val ∧ fresh b (f s i x).val :=
    (mem_filter.mp (f s i x).property).2
  have atSide (s : Bool) : ∃ p : Equiv.Perm V,
      (∀ x, ¬ fresh b x → p x = x) ∧ ∀ i x, x ∈ A s i → Down b R s i (p x) := by
    let U := {x : V // ¬ fresh b x}
    let W := Σ i, ↥(A s i)
    let src : U ⊕ W → V := Sum.elim Subtype.val (fun w => w.2.val)
    let dst : U ⊕ W → V := Sum.elim Subtype.val (fun w => (f s w.1 w.2).val)
    have first (x : U) (i : Fin 12) (y : ↥(A s i)) : x.val ≠ y.val := by
      intro eq
      exact x.property (eq.symm ▸ sp s i y.val y.property)
    have last (x : U) (i : Fin 12) (y : ↥(A s i)) : x.val ≠ (f s i y).val := by
      intro eq
      exact x.property (eq.symm ▸ (props s i y).2)
    have agreement : ∀ a c, src a = src c ↔ dst a = dst c := by
      rintro (x | ⟨i,x⟩) (y | ⟨j,y⟩)
      · exact Iff.rfl
      · exact iff_of_false (first x j y) (last x j y)
      · exact iff_of_false (first y i x).symm (last y i x).symm
      · change x.val = y.val ↔ (f s i x).val = (f s j y).val
        constructor
        · intro eq
          have ij := dis s i j _ x.property (eq.symm ▸ y.property)
          subst j
          have ex : x = y := Subtype.ext eq
          rw [ex]
        · intro eq
          have yi := (props s j y).1
          rw [← eq] at yi
          have ij := (props s i x).1.unique h t yi
          subst j
          exact congrArg Subtype.val ((f s i).injective (Subtype.ext eq))
    obtain ⟨p,hp⟩ := extend_labels src dst agreement
    refine ⟨p,fun x hx => hp (.inl ⟨x,hx⟩),?_⟩
    intro i x hx
    have eq : p x = (f s i ⟨x,hx⟩).val := hp (.inr ⟨i,⟨x,hx⟩⟩)
    rw [eq]
    exact (props s i ⟨x,hx⟩).1
  choose r fixed mapped using atSide
  exact ⟨r,fixed,mapped⟩

theorem Trees.fix (t : Trees b R) (r : Perms)
    (fix : ∀ s x, ¬ fresh b x → r s x = x) : Trees b (renamed R r) := by
  have root (s) := fix s 0 ((show ∀ c, ¬ fresh c 0 by decide) b)
  have first (s) (i : Fin 3) := fix s (Fin.ofNat 35 (1+i.val))
    ((show ∀ c, ∀ j : Fin 3, ¬ fresh c (Fin.ofNat 35 (1+j.val)) by decide) b i)
  have second (s) (j : Fin 6) := fix s (Fin.ofNat 35 (4+j.val))
    ((show ∀ c, ∀ i : Fin 6, ¬ fresh c (Fin.ofNat 35 (4+i.val)) by decide) b j)
  have last (s) (k : Fin 12) := fix s (leaf b k)
    ((show ∀ c i, ¬ fresh c (leaf c i) by decide) b k)
  constructor
  · intro s i
    rw [renamed_side]
    change side R s (r s 0) (r (!s) (Fin.ofNat 35 (1+i.val))) = true
    rw [root, first]
    exact t.one s i
  · intro s j
    rw [renamed_side, Bool.not_not]
    change side R (!s) (r (!s) (Fin.ofNat 35 (1+(Cage70.Twins.up j).val))) (r s (Fin.ofNat 35 (4+j.val))) = true
    rw [first, second]
    exact t.two s j
  · intro s i
    rw [renamed_side]
    change side R s (r s (Fin.ofNat 35 (4+(down i).val))) (r (!s) (leaf b i)) = true
    rw [second, last]
    exact t.three s i
  · intro s i hi
    rw [renamed_distant, root, first]
    exact t.remote s i hi

theorem meet_fix {s : Bool} {i j : Fin 12} (r : Perms)
    (fix : ∀ s x, ¬ fresh b x → r s x = x) :
    Meet b (renamed R r) s i j ↔ Meet b R s i j := by
  have old : ∀ c i, ¬ fresh c (leaf c i) := by decide
  unfold Meet
  rw [renamed_side]
  change (active b i ∧ active b j ∧ side R s (r s (leaf b j)) (r (!s) (leaf b i)) = true) ↔ _
  rw [fix _ _ (old b j), fix _ _ (old b i)]

theorem down_fix {s : Bool} {i : Fin 12} {x : V} (r : Perms)
    (fix : ∀ s x, ¬ fresh b x → r s x = x) :
    Down b (renamed R r) s i x ↔ Down b R s i (r s x) := by
  have first : ∀ c i, ¬ fresh c (parent i) := by decide
  have last : ∀ c i, ¬ fresh c (leaf c i) := by decide
  unfold Down
  rw [renamed_side]
  change (parent i ≠ x ∧ side R s (r s x) (r (!s) (leaf b i)) = true) ↔ _
  rw [fix _ _ (last b i)]
  have eq : parent i = r s x ↔ parent i = x := by
    calc
      _ ↔ r s (parent i) = r s x := by rw [fix _ _ (first b i)]
      _ ↔ _ := (r s).injective.eq_iff
  exact and_congr (not_congr eq.symm) Iff.rfl

end Cage70.Twins

#print axioms Cage70.Twins.attach
#print axioms Cage70.Twins.Trees.fix

#print axioms Cage70.Twins.meet_fix
#print axioms Cage70.Twins.down_fix
