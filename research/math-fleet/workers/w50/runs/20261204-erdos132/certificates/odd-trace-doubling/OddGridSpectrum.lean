import OddGridAxis

namespace Erdos132.OddGridSpectrum

open AmbientTrace OddGridAxis PhysicalOddSpokes
open scoped Classical BigOperators

noncomputable def traces (q : ℕ) : Finset ℂ := (grid q).image trc
noncomputable def chordBank (q : ℕ) : Finset ℂ := bank (traces q) 2 (-1)
noncomputable def corePalette (q : ℕ) : Finset ℂ := insert 1 ((chordBank q).erase 0)
noncomputable def palette (A : Finset ℂ) : Finset ℂ :=
  A.offDiag.image (fun e => (((dist e.1 e.2)^2 : ℝ) : ℂ))

theorem traces_degree {q : ℕ} (pos : 0<q) {ζ : ℂ} (hz : IsPrimitiveRoot ζ q) :
    q≤2*(traces q).card := by
  classical
  let G := grid q
  have bounded (d : ℂ) (hd : d∈traces q) : (G.filter (fun x => trc x=d)).card≤2 := by
    obtain ⟨t,ht,et⟩ := Finset.mem_image.mp hd
    have tn := nonzero_of_unit (unit_of_root pos.ne' ((mem_grid pos).mp ht))
    have sub : G.filter (fun x => trc x=d)⊆{t,t⁻¹} := by
      intro x hx
      obtain ⟨xG,eq⟩ := Finset.mem_filter.mp hx
      have xn := nonzero_of_unit (unit_of_root pos.ne' ((mem_grid pos).mp xG))
      rcases trace_fiber xn tn (eq.trans et.symm) with l|r
      · exact Finset.mem_insert.mpr (Or.inl l)
      · exact Finset.mem_insert_of_mem (Finset.mem_singleton.mpr r)
    have two : ({t,t⁻¹}:Finset ℂ).card≤2 := by simpa using Finset.card_insert_le t ({t⁻¹}:Finset ℂ)
    exact (Finset.card_le_card sub).trans two
  calc
    q = G.card := hz.card_nthRootsFinset.symm
    _ = ∑ d∈traces q,(G.filter (fun x => trc x=d)).card := Finset.card_eq_sum_card_image trc G
    _ ≤ ∑ _d∈traces q,(2:ℕ) := Finset.sum_le_sum bounded
    _ = _ := by simp [Nat.mul_comm]

theorem radial_missing (m : ℕ) : 1∉chordBank (2*m+1) := by
  intro bad
  obtain ⟨x,hx,eq⟩ := Finset.mem_image.mp bad
  obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hx
  have qpos : 0<2*m+1 := by omega
  have power := (mem_grid qpos).mp ht
  have tn := nonzero_of_unit (unit_of_root qpos.ne' power)
  change 2+(-1)*trc t=1 at eq
  have raw : trc t=1 := by linear_combination -eq
  change t+t⁻¹=1 at raw
  have quad : t^2-t+1=0 := by
    have mul := congrArg (fun x : ℂ => x*t) raw
    change (t+t⁻¹)*t=1*t at mul
    rw [add_mul,inv_mul_cancel₀ tn,one_mul] at mul
    linear_combination mul
  have cube : t^3=(-1:ℂ) := by linear_combination (t+1)*quad
  have one : (t^3)^(2*m+1)=1 := by
    rw [←pow_mul,Nat.mul_comm 3,pow_mul,power,one_pow]
  rw [cube,pow_add,pow_mul] at one
  norm_num at one

theorem bank_size (G : Finset ℂ) {a b : ℂ} (bn : b≠0) : (bank G a b).card=G.card := by
  classical
  apply Finset.card_image_of_injective
  intro x y eq
  exact mul_left_cancel₀ bn (add_left_cancel eq)

theorem core_size (m : ℕ) {ζ : ℂ} (hz : IsPrimitiveRoot ζ (2*m+1)) :
    m+1≤(corePalette (2*m+1)).card := by
  classical
  let q := 2*m+1
  have pos : 0<q := by dsimp [q];omega
  have oneG : (1:ℂ)∈grid q := (mem_grid pos).mpr (one_pow q)
  have zero : (0:ℂ)∈chordBank q := Finset.mem_image.mpr
    ⟨trc 1,Finset.mem_image_of_mem _ oneG,by norm_num [trc]⟩
  have away : (1:ℂ)∉(chordBank q).erase 0 := fun h => radial_missing m (Finset.mem_of_mem_erase h)
  have count : (chordBank q).card=(traces q).card := bank_size _ (by norm_num)
  have bound := traces_degree pos hz
  change m+1≤(insert (1:ℂ) ((chordBank q).erase 0)).card
  rw [Finset.card_insert_of_notMem away,Finset.card_erase_of_mem zero,count]
  dsimp [q] at bound
  omega

theorem core_real {q : ℕ} (pos : 0<q) (d : ℂ) (hd : d∈corePalette q) :
    ∃v∈insert (1:ℝ) (chords (grid q)),d=((v^2:ℝ):ℂ) ∧ 0≤v := by
  classical
  rcases Finset.mem_insert.mp hd with eq | nonzero
  · exact ⟨1,Finset.mem_insert_self _ _,by simp [eq],by norm_num⟩
  obtain ⟨dn,ordinary⟩ := Finset.mem_erase.mp nonzero
  obtain ⟨t,ht,eq⟩ := Finset.mem_image.mp ordinary
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp ht
  have oneG : (1:ℂ)∈grid q := (mem_grid pos).mpr (one_pow q)
  have ne : x≠1 := by
    rintro rfl
    exact dn (by simpa [trc] using eq.symm)
  refine ⟨dist x 1,Finset.mem_insert_of_mem (Finset.mem_image.mpr
    ⟨(x,1),Finset.mem_offDiag.mpr ⟨hx,oneG,ne⟩,rfl⟩),?_,dist_nonneg⟩
  rw [old_squared (unit_of_root pos.ne' ((mem_grid pos).mp hx)) (by norm_num),div_one]
  change 2+(-1)*trc x=d at eq
  linear_combination -eq

theorem core_contained {q : ℕ} (pos : 0<q) {A : Finset ℂ}
    (sub : grid q⊆A) (center : (0:ℂ)∈A) : corePalette q⊆palette A := by
  classical
  intro d hd
  obtain ⟨v,hv,eq,_⟩ := core_real pos d hd
  rcases Finset.mem_insert.mp hv with radial|circular
  · have oneA := sub ((mem_grid pos).mpr (one_pow q))
    exact Finset.mem_image.mpr ⟨(0,1),Finset.mem_offDiag.mpr ⟨center,oneA,by norm_num⟩,
      by rw [eq,radial];norm_num [dist_eq_norm]⟩
  · obtain ⟨⟨x,y⟩,off,ev⟩ := Finset.mem_image.mp circular
    obtain ⟨xG,yG,ne⟩ := Finset.mem_offDiag.mp off
    exact Finset.mem_image.mpr ⟨(x,y),Finset.mem_offDiag.mpr ⟨sub xG,sub yG,ne⟩,
      by rw [eq,ev]⟩

theorem new_room_for {m r : ℕ} {ζ : ℂ} (hz : IsPrimitiveRoot ζ (2*m+1)) {A : Finset ℂ}
    (sub : grid (2*m+1)⊆A) (center : (0:ℂ)∈A) (cap : (palette A).card≤m+1+r) :
    (palette A\corePalette (2*m+1)).card≤r := by
  have inc := core_contained (by omega : 0<2*m+1) sub center
  have enough := core_size m hz
  rw [Finset.card_sdiff_of_subset inc]
  omega

theorem outsider_room_for {m r : ℕ} {ζ z : ℂ} (hz : IsPrimitiveRoot ζ (2*m+1)) {A : Finset ℂ}
    (sub : grid (2*m+1)⊆A) (center : (0:ℂ)∈A) (zA : z∈A) (outside : z∉grid (2*m+1))
    (cap : (palette A).card≤m+1+r) :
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
  have incl : R.image square⊆palette A\corePalette (2*m+1) := by
    intro u hu
    obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨present,novel⟩ := Finset.mem_sdiff.mp hd
    obtain ⟨x,hx,ex⟩ := Finset.mem_image.mp present
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_image.mpr
      ⟨(z,x),Finset.mem_offDiag.mpr ⟨zA,sub hx,fun eq => outside (eq.symm ▸ hx)⟩,
        congrArg square ex⟩,?_⟩
    intro old
    obtain ⟨v,hv,e,v0⟩ := core_real (by omega : 0<2*m+1) _ old
    have ee : d^2=v^2 := Complex.ofReal_injective e
    have hit : d=v := (pow_left_inj₀ (nonneg hd) v0 (by decide : (2:ℕ)≠0)).mp ee
    exact novel (hit.symm ▸ hv)
  have bound := (Finset.card_le_card incl).trans (new_room_for hz sub center cap)
  rwa [Finset.card_image_of_injOn inj] at bound

#print axioms traces_degree
#print axioms radial_missing
#print axioms core_size
#print axioms outsider_room_for

end Erdos132.OddGridSpectrum
