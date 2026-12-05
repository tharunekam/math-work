import EmptyArcLift

namespace W91.EmptyArcExtension

theorem marked_pair_unique {G : Type*} [AddCommGroup G] {S : Set G} (hs : IsSidon S)
    {d x y : G} (hd : d ≠ 0) (hx : x ∈ S) (hy : y ∈ S)
    (hxd : x+d ∈ S) (hyd : y+d ∈ S) : x=y := by
  rcases hs x hx y hy (y+d) hyd (x+d) hxd (by abel) with ha | ha
  · exact ha.1
  · have h : x+d=x+0 := by simpa using ha.1.symm
    exact (hd (add_left_cancel h)).elim

def avoids {M : ℕ} (S : Finset (ZMod M)) (L : ℕ) (t : ZMod M) : Prop :=
  ∀ i : ℕ, i<L → t+(i : ZMod M) ∉ S

/-- Two different starting phases with L empty sites force an arc one site longer. -/
theorem two_phases_extend {M : ℕ} [NeZero M] (S : Finset (ZMod M))
    (hs : IsSidon (S : Set (ZMod M))) (L : ℕ) (hL : L+1 < M)
    {t u : ZMod M} (htu : t ≠ u) (ht : avoids S L t) (hu : avoids S L u) :
    ∃ v : ZMod M, avoids S (L+1) v := by
  classical
  by_contra hnone
  have edge (w : ZMod M) (hw : avoids S L w) : w-1 ∈ S ∧ w+(L : ZMod M) ∈ S := by
    constructor
    · by_contra h
      apply hnone
      refine ⟨w-1, ?_⟩
      intro i hi
      cases i with
      | zero => simpa using h
      | succ j =>
        have he : w-1+((j+1 : ℕ) : ZMod M) = w+(j : ZMod M) := by push_cast; abel
        rw [show j.succ = j+1 from rfl, he]
        exact hw j (by omega)
    · by_contra h
      apply hnone
      refine ⟨w, ?_⟩
      intro i hi
      by_cases hi' : i<L
      · exact hw i hi'
      · have he : i=L := by omega
        simpa only [he] using h
  have hd : ((L+1 : ℕ) : ZMod M) ≠ 0 := by
    intro h
    have hval := congrArg ZMod.val h
    rw [ZMod.val_natCast_of_lt hL, ZMod.val_zero] at hval
    omega
  have eqend (w : ZMod M) : w-1+((L+1 : ℕ) : ZMod M) = w+(L : ZMod M) := by
    push_cast
    abel
  obtain ⟨ht₀,ht₁⟩ := edge t ht
  obtain ⟨hu₀,hu₁⟩ := edge u hu
  have he : t-1=u-1 := marked_pair_unique hs hd ht₀ hu₀
    ((eqend t).symm ▸ ht₁) ((eqend u).symm ▸ hu₁)
  exact htu (by simpa using congrArg (fun z : ZMod M => z+1) he)

end W91.EmptyArcExtension
