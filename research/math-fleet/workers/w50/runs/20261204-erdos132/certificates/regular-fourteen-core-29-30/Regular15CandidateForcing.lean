import Regular15PhysicalBanks

namespace Erdos132.RegularFifteenCandidateForcing

open RegularFifteenCoreCounts RegularFifteenCoreCounts.Quartic
open scoped Classical

noncomputable def O : Finset ℝ := old.toFinset.image (value theta)
noncomputable def U : Finset ℝ := traces.toFinset.image (value theta)
noncomputable def R (b : ℝ) : Finset ℝ := U.image (fun t => 1+b^2-b*t)

private theorem old_sep : separated old=true := by decide +kernel
private theorem traces_sep : separated traces=true := by decide +kernel

theorem old_size : O.card=7 := by
  change (old.toFinset.image (value theta)).card=7
  rw [evaluated_card theta_quartic old old_sep]
  decide

theorem trace_size : U.card=8 := by
  change (traces.toFinset.image (value theta)).card=8
  rw [evaluated_card theta_quartic traces traces_sep]
  decide

theorem radial_size {b : ℝ} (bn : b≠0) : (R b).card=8 := by
  have injective : Function.Injective (fun t : ℝ => 1+b^2-b*t) := by
    intro v w e
    exact mul_left_cancel₀ bn (show b*v=b*w by linear_combination -e)
  unfold R
  rw [Finset.card_image_of_injective _ injective,trace_size]

private def traceRow (i : Fin 8) := (traces[i.val]?).getD (constant 0)
private def oldRow (i : Fin 7) := (old[i.val]?).getD (constant 0)
private theorem trace_rows : traces.toFinset=Finset.univ.image traceRow := by decide +kernel
private theorem old_rows : old.toFinset=Finset.univ.image oldRow := by decide +kernel

theorem pair_forces {b : ℝ} (bn : b≠0) (nu : b^2≠1) (two : 1<(R b∩O).card) :
    b∈candidateValues ∧ b⁻¹∈candidateValues := by
  obtain ⟨h,hh,k,hk,hk'⟩ := Finset.one_lt_card.mp two
  obtain ⟨rh,oh⟩ := Finset.mem_inter.mp hh
  obtain ⟨rk,ok⟩ := Finset.mem_inter.mp hk
  obtain ⟨u,hu,ehu⟩ := Finset.mem_image.mp rh
  obtain ⟨v,hv,ekv⟩ := Finset.mem_image.mp rk
  obtain ⟨p,hp,ep⟩ := Finset.mem_image.mp hu
  obtain ⟨q,hq,eq⟩ := Finset.mem_image.mp hv
  obtain ⟨l,hl,el⟩ := Finset.mem_image.mp oh
  obtain ⟨m,hm,em⟩ := Finset.mem_image.mp ok
  rw [trace_rows] at hp
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hp
  have neq : value theta (traceRow i)≠value theta q := by
    intro e
    have uv : u=v := ep.symm.trans (e.trans eq)
    exact hk' (by rw [←ehu,←ekv,uv])
  apply two_hits_sound (pin_certificate i (List.mem_toFinset.mp hq)
    (List.mem_toFinset.mp hl) (List.mem_toFinset.mp hm)) neq bn nu
  · rw [ep]
    exact ehu.trans el.symm
  · rw [eq]
    exact ekv.trans em.symm

theorem ratio_forces {b x z : ℝ} (nu : b^2≠1) (ox : x∈O) (oz : z∈O) (ratio : x=z*b^2)
    (hit : (R b∩O).Nonempty) : b∈candidateValues := by
  obtain ⟨d,hd⟩ := hit
  obtain ⟨rd,od⟩ := Finset.mem_inter.mp hd
  obtain ⟨v,hv,ev⟩ := Finset.mem_image.mp rd
  obtain ⟨w,hw,ew⟩ := Finset.mem_image.mp hv
  obtain ⟨l,hl,el⟩ := Finset.mem_image.mp od
  obtain ⟨a,ha,ea⟩ := Finset.mem_image.mp ox
  obtain ⟨c,hc,ec⟩ := Finset.mem_image.mp oz
  rw [old_rows] at ha
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ha
  apply ratio_hit_sound (ratio_certificate i (List.mem_toFinset.mp hc)
      (List.mem_toFinset.mp hw) (List.mem_toFinset.mp hl))
    (RegularFifteenPhysicalBanks.old_nonzero (List.mem_toFinset.mp hc))
    (RegularFifteenPhysicalBanks.trace_nonzero (List.mem_toFinset.mp hw)) nu
  · rwa [ea,ec]
  · rw [ew]
    exact ev.trans el.symm

/-- Two distinct internal offsets of the secondary orbit already suffice to
force its signed scale into the twelve-element characteristic-zero list. -/
theorem force (D I : Finset ℝ) (b : ℝ) (bn : b≠0) (nu : b^2≠1)
    (budget : D.card≤14) (oldD : O⊆D) (rowD : R b⊆D)
    (offsets : I⊆O) (two : 1<I.card) (inside : ∀i∈I,i*b^2∈D) :
    b∈candidateValues := by
  classical
  by_cases twoOld : 1<(R b∩O).card
  · exact (pair_forces bn nu twoOld).1
  have count := Finset.card_union_add_card_inter (R b) O
  rw [old_size,radial_size bn] at count
  have us : R b∪O⊆D := Finset.union_subset rowD oldD
  have bd := Finset.card_le_card us
  have union : R b∪O=D := Finset.eq_of_subset_of_card_le us (by omega)
  have one : (R b∩O).Nonempty := Finset.card_pos.mp (by omega)
  by_cases collision : ∃z∈I,z*b^2∈O
  · obtain ⟨z,zi,zo⟩ := collision
    exact ratio_forces nu zo (offsets zi) rfl one
  have contained : I⊆R b⁻¹∩O := by
    intro z zi
    refine Finset.mem_inter.mpr ⟨?_,offsets zi⟩
    have hz := inside z zi
    rw [←union] at hz
    have inR := (Finset.mem_union.mp hz).resolve_right (fun h => collision ⟨z,zi,h⟩)
    obtain ⟨t,ht,e⟩ := Finset.mem_image.mp inR
    refine Finset.mem_image.mpr ⟨t,ht,?_⟩
    change 1+(b⁻¹)^2-b⁻¹*t=z
    field_simp [bn] <;> nlinarith [e]
  have ni : (b⁻¹)^2≠1 := by
    intro e
    apply nu
    simpa only [inv_pow,inv_eq_one] using e
  have found := (pair_forces (inv_ne_zero bn) ni
    (lt_of_lt_of_le two (Finset.card_le_card contained))).2
  simpa using found

#print axioms old_size
#print axioms radial_size
#print axioms pair_forces
#print axioms ratio_forces
#print axioms force

end Erdos132.RegularFifteenCandidateForcing
