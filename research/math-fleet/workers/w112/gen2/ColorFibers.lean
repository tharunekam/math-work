import RainbowFaces

/-! Entire color fibers forced by physical stopping. -/
namespace W112.ColorFibers
open OMA.S_mo_364725 OMA.R_mo_364725_R2 W112.SecondWeight W112.StoppingFamilies

/-- On any rainbow stopped family, one member forces every rainbow face
with the same color set. All substitutions use edges of the Johnson graph. -/
theorem full_fiber {m k p : ℕ} {C : Family m} (color : Fin m → Fin k)
    (degree : ∀ s∈C,s.card=p) (rainbow : ∀ s∈C,Set.InjOn color (↑s : Set (Fin m)))
    (stop : Stopping C) {t : Face m} (dt : t.card=p) (proper : Set.InjOn color (↑t : Set (Fin m)))
    (supported : ∃ s∈C,t.image color=s.image color) : t∈C := by
  classical
  have descend (n : ℕ) : ∀ s∈C,t.image color=s.image color → (t\s).card=n → t∈C := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro s sc equal count
      by_cases already : t=s
      · exact already ▸ sc
      have newVertex : ¬t⊆s := fun h => already (Finset.eq_of_subset_of_card_le h (by rw [dt,degree s sc]))
      obtain ⟨z,zt,zs⟩ := Finset.not_subset.mp newVertex
      have zimage : color z∈s.image color := equal ▸ Finset.mem_image.mpr ⟨z,zt,rfl⟩
      obtain ⟨x,xs,same⟩ := Finset.mem_image.mp zimage
      have different : x≠z := fun eq => zs (eq ▸ xs)
      have xt : x∉t := fun hx => different (proper hx zt same)
      obtain ⟨q,qc,zq,inside⟩ := stop s sc z zs
      have xq : x∉q := fun hx => different ((rainbow q qc) hx zq same)
      have xbig : x∈insert z s := Finset.mem_insert_of_mem xs
      have exactFace : q=(insert z s).erase x := Finset.eq_of_subset_of_card_le (by
        intro u hu
        exact Finset.mem_erase.mpr ⟨fun eq => xq (eq ▸ hu),inside hu⟩)
        (by rw [Finset.card_erase_of_mem xbig,Finset.card_insert_of_notMem zs,degree s sc,degree q qc]; omega)
      have picture : q.image color=s.image color := by
        ext label
        constructor
        · intro h
          obtain ⟨u,uq,ul⟩ := Finset.mem_image.mp h
          rcases Finset.mem_insert.mp (inside uq) with uz | us
          · exact Finset.mem_image.mpr ⟨x,xs,same.trans (uz ▸ ul)⟩
          · exact Finset.mem_image.mpr ⟨u,us,ul⟩
        · intro h
          obtain ⟨u,us,ul⟩ := Finset.mem_image.mp h
          by_cases ux : u=x
          · subst u
            exact Finset.mem_image.mpr ⟨z,zq,same.symm.trans ul⟩
          · have uq : u∈q := exactFace ▸ Finset.mem_erase.mpr ⟨ux,Finset.mem_insert_of_mem us⟩
            exact Finset.mem_image.mpr ⟨u,uq,ul⟩
      have smaller : t\q=(t\s).erase z := by
        ext u
        rw [exactFace]
        simp only [Finset.mem_sdiff,Finset.mem_erase,Finset.mem_insert]
        constructor
        · rintro ⟨ut,no⟩
          have ux : u≠x := fun e => xt (e ▸ ut)
          exact ⟨fun uz => no ⟨ux,Or.inl uz⟩,ut,fun us => no ⟨ux,Or.inr us⟩⟩
        · rintro ⟨uz,ut,us⟩
          exact ⟨ut,fun h => h.2.elim uz us⟩
      have member : z∈t\s := Finset.mem_sdiff.mpr ⟨zt,zs⟩
      have less : (t\q).card<n := by
        rw [smaller,Finset.card_erase_of_mem member]
        have positive := Finset.card_pos.mpr ⟨z,member⟩
        omega
      exact ih _ less q qc (equal.trans picture.symm) rfl
  obtain ⟨s,sc,equal⟩ := supported
  exact descend _ s sc equal rfl

#print axioms W112.ColorFibers.full_fiber

end W112.ColorFibers
