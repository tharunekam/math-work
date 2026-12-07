import OddGridSpectrum

namespace Erdos132.BareSpectrum

open OddGridAxis PhysicalOddSpokes OddGridSpectrum
open scoped Classical

noncomputable def original (q : ℕ) : Finset ℂ := (chordBank q).erase 0

theorem old_size (m : ℕ) {ζ : ℂ} (hz : IsPrimitiveRoot ζ (2*m+1)) :
    m≤(original (2*m+1)).card := by
  have lower := core_size m hz
  have upper := Finset.card_insert_le (1:ℂ) (original (2*m+1))
  change m+1≤(insert (1:ℂ) (original (2*m+1))).card at lower
  omega

theorem old_contained {m : ℕ} {A : Finset ℂ} (sub : grid (2*m+1)⊆A) :
    original (2*m+1)⊆palette A := by
  classical
  have pos : 0<2*m+1 := by omega
  intro d hd
  obtain ⟨v,hv,eq,_⟩ := core_real pos d (Finset.mem_insert_of_mem hd)
  have ordinary : v∈chords (grid (2*m+1)) := by
    rcases Finset.mem_insert.mp hv with one|t
    · have e : d=1 := by simpa [one] using eq
      exact False.elim (radial_missing m (e ▸ Finset.mem_of_mem_erase hd))
    · exact t
  obtain ⟨⟨x,y⟩,off,ev⟩ := Finset.mem_image.mp ordinary
  obtain ⟨xG,yG,ne⟩ := Finset.mem_offDiag.mp off
  exact Finset.mem_image.mpr ⟨(x,y),Finset.mem_offDiag.mpr ⟨sub xG,sub yG,ne⟩,by rw [eq,ev]⟩

theorem new_room {m r : ℕ} {ζ : ℂ} (hz : IsPrimitiveRoot ζ (2*m+1)) {A : Finset ℂ}
    (sub : grid (2*m+1)⊆A) (cap : (palette A).card≤m+r) :
    (palette A\original (2*m+1)).card≤r := by
  have count := old_size m hz
  rw [Finset.card_sdiff_of_subset (old_contained sub)]
  omega

theorem outsider_room {m r : ℕ} {ζ z : ℂ} (hz : IsPrimitiveRoot ζ (2*m+1)) {A : Finset ℂ}
    (sub : grid (2*m+1)⊆A) (zA : z∈A) (outside : z∉grid (2*m+1))
    (cap : (palette A).card≤m+r) :
    (((grid (2*m+1)).image (dist z))\insert 1 (chords (grid (2*m+1)))).card≤r := by
  classical
  let G := grid (2*m+1)
  let R := G.image (dist z)\insert 1 (chords G)
  let square := fun d : ℝ => ((d^2 : ℝ):ℂ)
  have nonneg {t : ℝ} (ht : t∈R) : 0≤t := by
    obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp (Finset.mem_sdiff.mp ht).1
    exact dist_nonneg
  have inj : Set.InjOn square (↑R : Set ℝ) := by
    intro s hs t ht eq
    have e : s^2=t^2 := Complex.ofReal_injective eq
    exact (pow_left_inj₀ (nonneg hs) (nonneg ht) (by decide : (2:ℕ)≠0)).mp e
  have incl : R.image square⊆palette A\original (2*m+1) := by
    intro u hu
    obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨present,novel⟩ := Finset.mem_sdiff.mp hd
    obtain ⟨x,hx,ex⟩ := Finset.mem_image.mp present
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_image.mpr
      ⟨(z,x),Finset.mem_offDiag.mpr ⟨zA,sub hx,fun eq => outside (eq.symm ▸ hx)⟩,
        congrArg square ex⟩,?_⟩
    intro old
    obtain ⟨v,hv,e,v0⟩ := core_real (by omega : 0<2*m+1) _ (Finset.mem_insert_of_mem old)
    have ee : d^2=v^2 := Complex.ofReal_injective e
    have hit : d=v := (pow_left_inj₀ (nonneg hd) v0 (by decide : (2:ℕ)≠0)).mp ee
    exact novel (hit.symm ▸ hv)
  have bound := (Finset.card_le_card incl).trans (new_room hz sub cap)
  rwa [Finset.card_image_of_injOn inj] at bound


#print axioms old_size
#print axioms old_contained
#print axioms outsider_room

end Erdos132.BareSpectrum
