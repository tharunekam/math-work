import PaletteTransport

namespace EFL11.Cyclic

theorem available_mono_family {A P : Finset Block} (sub : A ⊆ P)
    {lab : Point → Point} {E : Block} {c : Point} (h : available A lab E c) :
    available P lab E c := by
  intro v hv w hsum
  rcases h v hv w hsum with eq | ⟨K,hK,hsize,hvK,hwK⟩
  · exact Or.inl eq
  · exact Or.inr ⟨K,sub hK,hsize,hvK,hwK⟩

theorem palette_between (A U P : Finset Block)
    (hA : A ⊆ P) (hU : P ⊆ U) (lin : packing P)
    (lab : Point → Point) (hl : Function.Injective lab) (g : Block → Point)
    (use : ∀ E ∈ U, available (insert E A) lab E (g E))
    (different : ∀ E ∈ U, ∀ F ∈ U, E ≠ F → (E ∩ F).card = 1 → g E ≠ g F) :
    hasPalette P := by
  refine ⟨lab,hl,g,?_,?_⟩
  · intro E hE
    apply available_mono_family (P := P) (h := use E (hU hE))
    intro K hK
    rcases Finset.mem_insert.mp hK with rfl | hK
    · exact hE
    · exact hA hK
  · intro E hE F hF ne meet
    apply different E (hU hE) F (hU hF) ne
    have lo := Finset.card_pos.mpr meet
    have hi := lin.2 E hE F hF ne
    omega

theorem midpoint_available (lab : Point → Point) (injective : Function.Injective lab)
    (a m b : Point) (mid : lab a + lab b = lab m + lab m)
    (size : 3 ≤ ({a,m,b} : Block).card) :
    available ({({a,m,b} : Block)} : Finset Block) lab {a,m,b} (lab m + lab m) := by
  intro v hv w hsum
  rcases Finset.mem_insert.mp hv with va | hv
  · subst v
    have wb : w = b := injective (add_left_cancel (hsum.trans mid.symm))
    subst w
    exact Or.inr ⟨_,Finset.mem_singleton_self _,size,by simp,by simp⟩
  · rcases Finset.mem_insert.mp hv with vm | vb
    · subst v
      exact Or.inl (injective (add_left_cancel hsum)).symm
    · have vb' := Finset.mem_singleton.mp vb
      subst v
      have wa : w = a := injective (add_left_cancel (hsum.trans (by simpa [add_comm] using mid.symm : lab m+lab m = lab b+lab a)))
      subst w
      exact Or.inr ⟨_,Finset.mem_singleton_self _,size,by simp,by simp⟩

end EFL11.Cyclic
