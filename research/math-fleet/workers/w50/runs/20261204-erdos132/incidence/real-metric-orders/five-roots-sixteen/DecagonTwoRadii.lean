import DecagonAffineShapes
import DecagonObserverIntervals
import DecagonPaletteBudget

namespace Erdos132.DecagonObserverLaw

noncomputable def oldPalette (g : ℝ) : Finset ℝ := by
  classical
  exact Finset.univ.image (old g)

theorem old_card {a b g : ℝ} (F : Frame a b g) : (oldPalette g).card = 4 := by
  classical
  have B := frame_bounds F
  have inj : Function.Injective (old g) := by
    intro i j h
    fin_cases i <;> fin_cases j <;> first | rfl | (simp [old] at h; linarith only [h,B.gl,B.gu])
  unfold oldPalette
  rw [Finset.card_image_of_injective _ inj]
  decide

private theorem possible {a b c d : Int} {x : ℝ} (h₁ : (a:ℝ) ≤ x ∧ x ≤ (b:ℝ))
    (h₂ : (c:ℝ) ≤ x ∧ x ≤ (d:ℝ)) : maybeOverlap a b c d := by
  have ad := h₁.1.trans h₂.2
  have cb := h₂.1.trans h₁.2
  exact ⟨by exact_mod_cast ad, by exact_mod_cast cb⟩

theorem index_of_old_intersection {a b g r : ℝ} (F : Frame a b g) (pos : 0 < r)
    (cap : spoke (-a) r ≤ 4) (hit : 0 < (palette a b r ∩ oldPalette g).card) :
    ∃ k : Fin 7, r = oldHitRadius a b g k := by
  classical
  obtain ⟨x,hx⟩ := Finset.card_pos.mp hit
  obtain ⟨h1,h2⟩ := Finset.mem_inter.mp hx
  obtain ⟨j,_,hj⟩ := Finset.mem_image.mp h1
  obtain ⟨h,_,hh⟩ := Finset.mem_image.mp h2
  exact old_hit_classified F pos cap j h (hj.trans hh.symm)

theorem few_old {a b g r : ℝ} (F : Frame a b g) (pos : 0 < r) (cap : spoke (-a) r ≤ 4) :
    (palette a b r ∩ oldPalette g).card ≤ 1 := by
  classical
  by_cases hit : 0 < (palette a b r ∩ oldPalette g).card
  · obtain ⟨k,rfl⟩ := index_of_old_intersection F pos cap hit
    let r := oldHitRadius a b g k
    let f := fun p : Fin 5 × Fin 4 => spoke (cosine a b p.1) r
    have sub : palette a b r ∩ oldPalette g ⊆ (maybeOld k).image f := by
      intro x hx
      obtain ⟨hl,hr⟩ := Finset.mem_inter.mp hx
      obtain ⟨i,_,hi⟩ := Finset.mem_image.mp hl
      obtain ⟨h,_,hh⟩ := Finset.mem_image.mp hr
      apply Finset.mem_image.mpr
      refine ⟨(i,h), ?_, hi⟩
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _, ?_⟩
      have xv := voice_enclosed F k i
      have xo := old_enclosed F h
      change _ ≤ 1000000000000*spoke (cosine a b i) r ∧ _ at xv
      rw [hi] at xv
      rw [hh] at xo
      exact possible xv xo
    exact (Finset.card_le_card sub).trans ((Finset.card_image_le).trans (single_old k))
  · omega

theorem few_fresh {a b g : ℝ} (F : Frame a b g) (k l : Fin 7) (ne : k ≠ l) :
    let r := oldHitRadius a b g k
    let s := oldHitRadius a b g l
    (((palette a b r \ oldPalette g) ∩ (palette a b s \ oldPalette g))).card ≤ 1 := by
  classical
  intro r s
  let f := fun p : Fin 5 × Fin 5 => spoke (cosine a b p.1) r
  have sub : (palette a b r \ oldPalette g) ∩ (palette a b s \ oldPalette g) ⊆
      (maybeFresh k l).image f := by
    intro x hx
    obtain ⟨h₁,h₂⟩ := Finset.mem_inter.mp hx
    obtain ⟨hr,no⟩ := Finset.mem_sdiff.mp h₁
    obtain ⟨hs,_⟩ := Finset.mem_sdiff.mp h₂
    obtain ⟨i,_,hi⟩ := Finset.mem_image.mp hr
    obtain ⟨j,_,hj⟩ := Finset.mem_image.mp hs
    have ni : i ≠ hitJ k := by
      rintro rfl
      apply no
      exact Finset.mem_image.mpr ⟨hitH k, Finset.mem_univ _, (actual_old F k).symm.trans hi⟩
    have nj : j ≠ hitJ l := by
      rintro rfl
      apply no
      exact Finset.mem_image.mpr ⟨hitH l, Finset.mem_univ _, (actual_old F l).symm.trans hj⟩
    apply Finset.mem_image.mpr
    refine ⟨(i,j),Finset.mem_filter.mpr ⟨Finset.mem_univ _,ni,nj,?_⟩,hi⟩
    have first := voice_enclosed F k i
    have second := voice_enclosed F l j
    change _ ≤ 1000000000000*spoke (cosine a b i) r ∧ _ at first
    change _ ≤ 1000000000000*spoke (cosine a b j) s ∧ _ at second
    rw [hi] at first
    rw [hj] at second
    exact possible first second
  exact (Finset.card_le_card sub).trans ((Finset.card_image_le).trans (single_fresh k l ne))

theorem two_distinct_edge_radii {a b g r s : ℝ} (F : Frame a b g)
    (hr : 0 < r) (hs : 0 < s) (ne : r ≠ s)
    (cr : spoke (-a) r ≤ 4) (cs : spoke (-a) s ≤ 4) :
    10 ≤ (oldPalette g ∪ palette a b r ∪ palette a b s).card := by
  apply ten_lengths _ _ _ (old_card F) (palette_card F hr) (palette_card F hs)
    (few_old F hr cr) (few_old F hs cs) (overlap_le_three F hr hs ne)
  intro h₁ h₂
  obtain ⟨k,hk⟩ := index_of_old_intersection F hr cr h₁
  obtain ⟨l,hl⟩ := index_of_old_intersection F hs cs h₂
  have distinct : k ≠ l := by
    rintro rfl
    exact ne (hk.trans hl.symm)
  rw [hk,hl]
  exact few_fresh F k l distinct

noncomputable def golden : ℝ := Real.sqrt 5
noncomputable def largeCos : ℝ := Real.sqrt ((5+golden)/8)
noncomputable def smallCos : ℝ := Real.sqrt ((5-golden)/8)

theorem actual_frame : Frame largeCos smallCos golden := by
  have g0 : 0 ≤ golden := Real.sqrt_nonneg _
  have gs : golden^2=5 := Real.sq_sqrt (by norm_num)
  have hp : 0 ≤ (5+golden)/8 := by linarith
  have hm : 0 ≤ (5-golden)/8 := by nlinarith
  refine ⟨g0,Real.sqrt_nonneg _,Real.sqrt_nonneg _,gs,?_,?_⟩
  · have h := Real.sq_sqrt hp
    change 8*(Real.sqrt ((5+golden)/8))^2=5+golden
    linarith
  · have h := Real.sq_sqrt hm
    change 8*(Real.sqrt ((5-golden)/8))^2=5-golden
    linarith

theorem canonical_edge_radii {r s : ℝ} (hr : 0 < r) (hs : 0 < s) (ne : r ≠ s)
    (cr : spoke (-largeCos) r ≤ 4) (cs : spoke (-largeCos) s ≤ 4) :
    10 ≤ (oldPalette golden ∪ palette largeCos smallCos r ∪ palette largeCos smallCos s).card :=
  two_distinct_edge_radii actual_frame hr hs ne cr cs

end Erdos132.DecagonObserverLaw

#print axioms Erdos132.DecagonObserverLaw.two_distinct_edge_radii
#print axioms Erdos132.DecagonObserverLaw.canonical_edge_radii
