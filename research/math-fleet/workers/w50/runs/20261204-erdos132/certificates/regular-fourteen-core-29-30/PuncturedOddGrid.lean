import OddOrbitRows

namespace Erdos132.PuncturedOddGrid

open AmbientTrace PhysicalOddSpokes OddGridAxis OddGridSpectrum OddSignedOrbit OddOrbitPure
open scoped Classical

theorem common_translate {q : ℕ} (pos : 0<q) {ζ : ℂ} (root : IsPrimitiveRoot ζ q)
    (B : Finset ℂ) (sub : B⊆grid q) (half : q<2*B.card) {t : ℂ} (ht : t∈grid q) :
    ∃ u∈B, t*u∈B := by
  classical
  let C := B.image (t*·)
  have tp := (mem_grid pos).mp ht
  have tn := nonzero_of_unit (unit_of_root pos.ne' tp)
  have card : C.card=B.card :=
    Finset.card_image_of_injective _ (fun x y e => mul_left_cancel₀ tn e)
  have bound : B∪C⊆grid q := by
    intro x hx
    rcases Finset.mem_union.mp hx with p|p
    · exact sub p
    · obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp p
      exact (mem_grid pos).mpr (by rw [mul_pow,tp,(mem_grid pos).mp (sub hu),one_mul])
  have union := Finset.card_le_card bound
  have balance := Finset.card_union_add_card_inter B C
  have gridSize : (grid q).card=q := root.card_nthRootsFinset
  have positive : 0<(B∩C).card := by omega
  obtain ⟨v,hv⟩ := Finset.card_pos.mp positive
  obtain ⟨inB,inC⟩ := Finset.mem_inter.mp hv
  obtain ⟨u,hu,e⟩ := Finset.mem_image.mp inC
  exact ⟨u,hu,e.symm ▸ inB⟩

theorem dense_chords {q : ℕ} (pos : 0<q) {ζ : ℂ} (root : IsPrimitiveRoot ζ q)
    {A B : Finset ℂ} (base : B⊆grid q) (inside : B⊆A) (half : q<2*B.card) :
    (chordBank q).erase 0⊆palette A := by
  classical
  intro d hd
  obtain ⟨nz,h⟩ := Finset.mem_erase.mp hd
  obtain ⟨s,hs,eq⟩ := Finset.mem_image.mp h
  obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hs
  have tn : t≠1 := by
    intro e
    apply nz
    rw [←eq,e]
    norm_num [trc]
  obtain ⟨u,hu,htu⟩ := common_translate pos root B base half ht
  have up := (mem_grid pos).mp (base hu)
  have un := nonzero_of_unit (unit_of_root pos.ne' up)
  have ne : t*u≠u := by
    intro e
    apply tn
    exact mul_right_cancel₀ un (show t*u=1*u by simpa using e)
  refine Finset.mem_image.mpr ⟨(t*u,u),Finset.mem_offDiag.mpr ⟨inside htu,inside hu,ne⟩,?_⟩
  change sqd (t*u) u=d
  have row := (grid_squared pos (base htu) (base hu)).1
  rw [mul_div_cancel_right₀ _ un] at row
  change 2+(-1)*trc t=d at eq
  rw [row,←eq]
  ring

theorem dense_scaled {q : ℕ} (pos : 0<q) {ζ : ℂ} (root : IsPrimitiveRoot ζ q)
    {A B : Finset ℂ} (base : B⊆grid q) (b : ℝ) (bn : b≠0)
    (inside : ∀ u∈B,u*(b:ℂ)∈A) (half : q<2*B.card) :
    (scaled q b).erase 0⊆palette A := by
  classical
  intro d hd
  obtain ⟨nz,h⟩ := Finset.mem_erase.mp hd
  obtain ⟨s,hs,eq⟩ := Finset.mem_image.mp h
  obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hs
  have tn : t≠1 := by
    rintro rfl
    apply nz
    rw [←eq]
    change 2*(b:ℂ)^2+(-(b:ℂ)^2)*trc 1=0
    norm_num [trc] <;> ring
  obtain ⟨u,hu,htu⟩ := common_translate pos root B base half ht
  have un := nonzero_of_unit (unit_of_root pos.ne' ((mem_grid pos).mp (base hu)))
  have bnC := Complex.ofReal_ne_zero.mpr bn
  have ne : (t*u)*(b:ℂ)≠u*(b:ℂ) := by
    intro e
    have e' := mul_right_cancel₀ bnC e
    exact tn (mul_right_cancel₀ un (show t*u=1*u by simpa using e'))
  refine Finset.mem_image.mpr ⟨((t*u)*(b:ℂ),u*(b:ℂ)),Finset.mem_offDiag.mpr
    ⟨inside _ htu,inside _ hu,ne⟩,?_⟩
  change sqd ((t*u)*(b:ℂ)) (u*(b:ℂ))=d
  have row := (grid_squared pos (base htu) (base hu)).1
  rw [mul_div_cancel_right₀ _ un] at row
  change 2*(b:ℂ)^2+(-(b:ℂ)^2)*trc t=d at eq
  rw [scale_sqd,row,←eq]
  ring

private theorem spoke {q : ℕ} (pos : 0<q) {ρ t : ℂ} (hr : ρ∈grid q) (ht : t∈grid q)
    (b : ℝ) : sqd (ρ*(b:ℂ)) (ρ*t)=1+(b:ℂ)^2+(-(b:ℂ))*trc t := by
  have ur := unit_of_root pos.ne' ((mem_grid pos).mp hr)
  have ut := unit_of_root pos.ne' ((mem_grid pos).mp ht)
  have iso : dist (ρ*(b:ℂ)) (ρ*t)=dist (b:ℂ) t := by
    rw [dist_eq_norm,←mul_sub,norm_mul,ur,one_mul,dist_eq_norm]
  unfold sqd
  rw [iso,squared _ t ut]
  simp only [Complex.conj_ofReal]
  unfold trc
  rw [div_eq_mul_inv]
  ring

/-- Erasing one primary vertex can lose at most one entry of a pinned row. -/
theorem radial_punctured {q : ℕ} (pos : 0<q) {A : Finset ℂ} {s ρ : ℂ}
    (core : (grid q).erase s⊆A) (hr : ρ∈grid q) (b : ℝ) (site : ρ*(b:ℂ)∈A)
    (outside : ρ*(b:ℂ)∉grid q) :
    radial q b⊆insert (sqd (ρ*(b:ℂ)) s) (palette A) := by
  classical
  intro d hd
  obtain ⟨v,hv,eq⟩ := Finset.mem_image.mp hd
  obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hv
  have put : ρ*t∈grid q := (mem_grid pos).mpr (by
    rw [mul_pow,(mem_grid pos).mp hr,(mem_grid pos).mp ht,one_mul])
  have value : sqd (ρ*(b:ℂ)) (ρ*t)=d := (spoke pos hr ht b).trans eq
  by_cases gone : ρ*t=s
  · exact Finset.mem_insert.mpr (Or.inl (gone ▸ value.symm))
  · refine Finset.mem_insert_of_mem (Finset.mem_image.mpr
      ⟨(ρ*(b:ℂ),ρ*t),Finset.mem_offDiag.mpr ⟨site,core (Finset.mem_erase.mpr ⟨gone,put⟩),
       fun e => outside (e.symm ▸ put)⟩,value⟩)

/-- Two directions in a secondary orbit jointly restore its entire radial
palette against a primary polygon missing one vertex. -/
theorem radial_restored {q : ℕ} (pos : 0<q) {A B : Finset ℂ} {s : ℂ}
    (core : (grid q).erase s⊆A) (base : B⊆grid q) (two : 1<B.card) (b : ℝ)
    (inside : ∀ρ∈B,ρ*(b:ℂ)∈A) (outside : ∀ρ∈B,ρ*(b:ℂ)∉grid q) :
    radial q b⊆palette A := by
  classical
  intro d hd
  obtain ⟨v,hv,eq⟩ := Finset.mem_image.mp hd
  obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hv
  have tn := nonzero_of_unit (unit_of_root pos.ne' ((mem_grid pos).mp ht))
  obtain ⟨u,hu,v,hv,uv⟩ := Finset.one_lt_card.mp two
  have pick : ∃ρ∈B,ρ*t≠s := by
    by_cases p : u*t=s
    · exact ⟨v,hv,fun e => uv (mul_right_cancel₀ tn (p.trans e.symm))⟩
    · exact ⟨u,hu,p⟩
  obtain ⟨ρ,hr,off⟩ := pick
  have good : ρ*t∈grid q := (mem_grid pos).mpr (by
    rw [mul_pow,(mem_grid pos).mp (base hr),(mem_grid pos).mp ht,one_mul])
  exact Finset.mem_image.mpr ⟨(ρ*(b:ℂ),ρ*t),Finset.mem_offDiag.mpr
    ⟨inside _ hr,core (Finset.mem_erase.mpr ⟨off,good⟩),fun e => outside _ hr (e.symm ▸ good)⟩,
      (spoke pos (base hr) ht b).trans eq⟩

#print axioms common_translate
#print axioms dense_chords
#print axioms dense_scaled
#print axioms radial_punctured
#print axioms radial_restored

end Erdos132.PuncturedOddGrid
