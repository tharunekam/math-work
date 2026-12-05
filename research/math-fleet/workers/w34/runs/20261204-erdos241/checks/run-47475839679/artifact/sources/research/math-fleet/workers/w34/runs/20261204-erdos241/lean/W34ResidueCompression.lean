import W34UpstreamBridge

/-! # Compress one full congruence class into a shorter integer interval -/

namespace W34ResidueCompression

open W34B3 W34Maximum W34UpstreamBridge

theorem compress {D : Finset ℕ} {N q r : ℕ} (hb : IsBh D r)
    (hN : D ⊆ Finset.Icc 1 N) (hq : 0 < q)
    (hcon : ∀ s ∈ D, ∀ t ∈ D, (q:ℤ) ∣ (t:ℤ)-s) :
    ∃ C : Finset ℕ, C ⊆ Finset.Icc 1 (N/q+1) ∧ IsBh C r ∧ C.card=D.card := by
  classical
  by_cases hn : D.Nonempty
  · obtain ⟨u,hu⟩ := hn
    let d := u % q
    let B := D.image (fun t => t/q)
    have hmod (t : ℕ) (ht : t ∈ D) : t % q = d :=
      (Nat.modEq_iff_dvd.mpr (hcon u hu t ht)).symm
    have hinv (t : ℕ) (ht : t ∈ D) : q*(t/q)+d=t := by
      rw [← hmod t ht, Nat.add_comm, Nat.mod_add_div]
    have hback : B.image (fun j => q*j+d) ⊆ D := by
      intro x hx
      obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hj
      rw [hinv t ht]
      exact ht
    have hB : IsBh B r :=
      (isBh_affine_iff B r q d hq).mp (isBh_mono_set hb hback)
    have hinj : Set.InjOn (fun t : ℕ => t/q) (↑D) := by
      intro s hs t ht h
      calc
        s = q*(s/q)+d := (hinv s hs).symm
        _ = q*(t/q)+d := by rw [show s/q=t/q from h]
        _ = t := hinv t ht
    refine ⟨B.image (fun j => j+1),?_,(isBh_translate_iff B r 1).mpr hB,?_⟩
    · intro x hx
      obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hj
      have htN := (Finset.mem_Icc.mp (hN ht)).2
      exact Finset.mem_Icc.mpr ⟨Nat.succ_le_succ (Nat.zero_le _), Nat.add_le_add_right (Nat.div_le_div_right htN) 1⟩
    · rw [Finset.card_image_of_injective _ (fun _ _ h => Nat.add_right_cancel h)]
      exact Finset.card_image_of_injOn hinj
  · have he := Finset.not_nonempty_iff_eq_empty.mp hn
    subst D
    exact ⟨∅,Finset.empty_subset _,hb,rfl⟩

theorem card_le_short_f {D : Finset ℕ} {N q r : ℕ} (hb : IsBh D r)
    (hN : D ⊆ Finset.Icc 1 N) (hq : 0 < q)
    (hcon : ∀ s ∈ D, ∀ t ∈ D, (q:ℤ) ∣ (t:ℤ)-s) :
    D.card ≤ Erdos241.f (N/q+1) r := by
  obtain ⟨C,hC,hbC,hcard⟩ := compress hb hN hq hcon
  rw [f_eq_maxCard,← hcard]
  exact card_le_maxCard hC hbC

end W34ResidueCompression
