import SingerBoundary
import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-! A nonempty Sidon set in any finite cyclic group yields an extra mark in
the interval one longer than its order, using the closed-period lift. -/

namespace W38.SingerBoundary

/-- Translate any member to zero, pass through the cyclic equivalence, and
lift both representatives of zero. The extremal function uses [1, |G|+1]. -/
theorem card_add_one_le_interval_of_cyclic_sidon {G : Type*}
    [AddCommGroup G] [Fintype G] [IsAddCyclic G] (S : Finset G)
    (hne : S.Nonempty) (hs : IsSidon (S : Set G)) :
    S.card + 1 ≤ Finset.maxSidonSubsetCard (Finset.Icc 1 (Nat.card G + 1)) := by
  classical
  obtain ⟨u, hu⟩ := hne
  let v := Nat.card G
  have hpos : 0 < Nat.card G := Nat.card_pos
  let : NeZero v := ⟨hpos.ne'⟩
  let e : G ≃+ ZMod v := (zmodAddCyclicAddEquiv (G := G) inferInstance).symm
  let f : G → ZMod v := fun x => e (x - u)
  have hf : Function.Injective f := by
    intro x y h
    have he : x - u = y - u := e.injective h
    simpa only [sub_add_cancel] using congrArg (fun z : G => z + u) he
  let A := S.image (fun x => (f x).val)
  have hbound : ∀ a ∈ A, a < v := by
    intro a ha
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp ha
    exact ZMod.val_lt _
  have hzero : 0 ∈ A := Finset.mem_image.mpr ⟨u, hu, by simp [f]⟩
  have htranslated : IsSidon (f '' (S : Set G)) := by
    rintro _ ⟨a, ha, rfl⟩ _ ⟨c, hc, rfl⟩ _ ⟨b, hb, rfl⟩ _ ⟨d, hd, rfl⟩ h
    have heq : (a - u) + (b - u) = (c - u) + (d - u) := by
      apply e.injective
      simpa only [map_add] using h
    have hsum : a + b = c + d := by
      have hcancel := congrArg (fun z : G => z + (u + u)) heq
      simpa only [sub_add_sub_comm, sub_add_cancel] using hcancel
    rcases hs a ha c hc b hb d hd hsum with h' | h'
    · exact Or.inl ⟨congrArg f h'.1, congrArg f h'.2⟩
    · exact Or.inr ⟨congrArg f h'.1, congrArg f h'.2⟩
  have hcast : IsSidon ((fun a : ℕ => (a : ZMod v)) '' (A : Set ℕ)) := by
    apply Set.IsSidon.subset htranslated
    rintro _ ⟨a, ha, rfl⟩
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha
    exact ⟨x, hx, (ZMod.natCast_zmod_val (f x)).symm⟩
  have hcard : A.card = S.card :=
    Finset.card_image_of_injective S ((ZMod.val_injective v).comp hf)
  simpa only [hcard] using card_add_one_le_maxSidonSubsetCard A hbound hzero hcast

end W38.SingerBoundary
