import UpstreamSinger707
import CyclicGapInterval

/-! The imported `UpstreamSinger707` is the unmodified OMA upstream proof
`proofs/Erdos707.erdos_707.variants.singer_construction.lean`, Git blob
523b9dd0a7d1f7596efe0a0f5a69da95d3474efd in `lefttosolve2/open-math-agents`.
Its proved declaration `OMA.solution` supplies the Singer set in natural
representatives. We transfer it to residues and apply the finite spacing bound. -/

namespace W91.Singer707Interval

theorem residue_ruler {M : ℕ} {B : Set ℕ} (hp : IsPerfectDifferenceSet B M)
    (hn : B.ncard ≠ 0) :
    ∃ S : Finset (ZMod M), S.card=B.ncard ∧ IsSidon (S : Set (ZMod M)) := by
  classical
  let f : ℕ → ZMod M := fun a => a
  have hi : Set.InjOn f B := by
    intro a ha c hc hac
    by_contra hne
    have hh : (a,c) ∈ B.offDiag := ⟨ha,hc,hne⟩
    exact hp.mapsTo hh (sub_eq_zero.mpr hac)
  let hf := Set.finite_of_ncard_ne_zero hn
  let T := hf.toFinset
  have hT : (T : Set ℕ) = B := hf.coe_toFinset
  have hiT : Set.InjOn f (T : Set ℕ) := by rwa [hT]
  refine ⟨T.image f,(Finset.card_image_of_injOn hiT).trans (Set.ncard_eq_toFinset_card B hf).symm,?_⟩
  intro a ha c hc b hb d hd hs
  obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨c,hc,rfl⟩ := Finset.mem_image.mp hc
  obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hb
  obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp hd
  by_cases hac : a=c
  · subst c
    exact Or.inl ⟨rfl,add_left_cancel hs⟩
  · have hdiff : f a-f c=f d-f b := sub_eq_sub_iff_add_eq_add.mpr (hs.trans (add_comm _ _))
    have hdb : d≠b := by
      rintro rfl
      exact hac (hiT ha hc (sub_eq_zero.mp (hdiff.trans (sub_self _))))
    have hacB : (a,c) ∈ B.offDiag := by rw [← hT]; exact ⟨ha,hc,hac⟩
    have hdbB : (d,b) ∈ B.offDiag := by rw [← hT]; exact ⟨hd,hb,hdb⟩
    have he : (a,c)=(d,b) := hp.injOn hacB hdbB hdiff
    exact Or.inr ⟨congrArg f (congrArg Prod.fst he),congrArg f (congrArg Prod.snd he).symm⟩

theorem prime_power_modular_ruler {q : ℕ} (hq : IsPrimePow q) :
    ∃ S : Finset (ZMod (q^2+q+1)), S.card=q+1 ∧ IsSidon (S : Set (ZMod (q^2+q+1))) := by
  obtain ⟨B,hp,hc⟩ := OMA.solution q hq
  obtain ⟨S,hn,hs⟩ := residue_ruler hp (by omega)
  exact ⟨S,hn.trans hc,hs⟩

theorem prime_power_interval {q : ℕ} (hq : IsPrimePow q) (hlarge : 10000000 ≤ q) :
    q+1 ≤ Finset.maxSidonSubsetCard
      (Finset.Icc 1 ((q^2+q+1)-15001*(q^2+q+1)/(10000*(q+1)))) := by
  have hS : ∃ S : Finset (ZMod (q*q+q+1)), S.card=q+1 ∧ IsSidon (S : Set (ZMod (q*q+q+1))) := by
    simpa only [pow_two] using prime_power_modular_ruler hq
  obtain ⟨S,hc,hs⟩ := hS
  simpa only [pow_two] using W91.CyclicGapInterval.singer_large q hlarge S hc hs

end W91.Singer707Interval
