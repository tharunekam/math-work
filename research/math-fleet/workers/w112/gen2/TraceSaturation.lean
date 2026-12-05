import StoppingFamilies

/-! Tightness in the physical exterior-cohort tally: removing a redundant
face keeps all tallies, contradicting the exact upper budget. -/
namespace W112.TraceSaturation
open OMA.R_mo_364725_R2 W112.SecondWeight W112.StoppingFamilies

def traces {m : ℕ} (M : Family m) (p : ℕ) (T : Face m) (w : Fin m) : Family m :=
  (T.powersetCard (p-1)).filter (fun r => insert w r∈M)

def pairs {m : ℕ} (M : Family m) (T : Face m) : Family m :=
  (M.filter (fun s => (s \ T).card=2)).image (fun s => s \ T)

/-- In an equality case no ridge may have more than two exterior vertices,
and the exterior pair uniquely identifies every ridge having two. -/
theorem saturated {m p : ℕ} {M : Family m} {T : Face m} (hp : 2≤p) (dt : T.card=p+1)
    (degrees : ∀ s∈M,s.card=p)
    (tight : M.card ≤ (M.filter (· ⊆ T)).card+
      (∑w∈Tᶜ,(traces M p T w).card)+(pairs M T).card) :
    (∀ s∈M,(s \ T).card≤2) ∧ Set.InjOn (fun s : Face m => s \ T)
      (↑(M.filter (fun s => (s \ T).card=2)) : Set (Face m)) := by
  classical
  have remove (s : Face m) (hs : s∈M) (large : 2≤(s \ T).card)
      (redundant : (s \ T).card=2 → ∃ t∈M,t≠s ∧ t \ T=s \ T) : False := by
    have inside : (M.erase s).filter (· ⊆ T)=M.filter (· ⊆ T) := by
      ext t
      simp only [Finset.mem_filter,Finset.mem_erase]
      constructor
      · rintro ⟨⟨_,hm⟩,sub⟩
        exact ⟨hm,sub⟩
      · rintro ⟨hm,sub⟩
        refine ⟨⟨?_,hm⟩,sub⟩
        intro eq
        have z := Finset.sdiff_eq_empty_iff_subset.mpr (eq ▸ sub)
        rw [z,Finset.card_empty] at large
        omega
    have single (w : Fin m) (hw : w∈Tᶜ) : traces (M.erase s) p T w=traces M p T w := by
      ext r
      simp only [traces,Finset.mem_filter,Finset.mem_erase]
      constructor
      · rintro ⟨pow,_,hm⟩
        exact ⟨pow,hm⟩
      · rintro ⟨pow,hm⟩
        refine ⟨pow,?_,hm⟩
        intro eq
        have outside := Finset.mem_compl.mp hw
        have small := (Finset.mem_powersetCard.mp pow).1
        have one : (insert w r \ T).card=1 := by
          rw [Finset.insert_sdiff_of_notMem _ outside,Finset.sdiff_eq_empty_iff_subset.mpr small]
          rfl
        rw [eq] at one
        omega
    have pairEq : pairs (M.erase s) T=pairs M T := by
      ext e
      constructor
      · intro h
        obtain ⟨t,h,c⟩ := Finset.mem_image.mp h
        obtain ⟨memb,sz⟩ := Finset.mem_filter.mp h
        exact Finset.mem_image.mpr ⟨t,Finset.mem_filter.mpr ⟨Finset.mem_of_mem_erase memb,sz⟩,c⟩
      · intro h
        obtain ⟨t,h,eq⟩ := Finset.mem_image.mp h
        obtain ⟨hm,sz⟩ := Finset.mem_filter.mp h
        by_cases same : t=s
        · subst t
          obtain ⟨u,um,ne,foot⟩ := redundant sz
          exact Finset.mem_image.mpr ⟨u,Finset.mem_filter.mpr
            ⟨Finset.mem_erase.mpr ⟨ne,um⟩,foot ▸ sz⟩,foot.trans eq⟩
        · exact Finset.mem_image.mpr ⟨t,Finset.mem_filter.mpr
            ⟨Finset.mem_erase.mpr ⟨same,hm⟩,sz⟩,eq⟩
    have bound := layer_tally (M:=M.erase s) hp dt (fun t ht => degrees t (Finset.mem_of_mem_erase ht))
    change ((M.erase s).filter (· ⊆ T)).card+(∑ w∈Tᶜ,(traces (M.erase s) p T w).card)+
      (pairs (M.erase s) T).card ≤ (M.erase s).card at bound
    rw [inside,pairEq,Finset.sum_congr rfl (fun w hw => congrArg Finset.card (single w hw)),
      Finset.card_erase_of_mem hs] at bound
    have pos := Finset.card_pos.mpr (show M.Nonempty from ⟨s,hs⟩)
    omega
  constructor
  · intro s hs
    by_contra! large
    exact remove s hs (by omega) (fun eq => by omega)
  · intro s hs t ht eq
    obtain ⟨sm,sz⟩ := Finset.mem_filter.mp hs
    obtain ⟨tm,_⟩ := Finset.mem_filter.mp ht
    by_contra distinct
    exact remove s sm (by omega) (fun _ => ⟨t,tm,Ne.symm distinct,eq.symm⟩)


/-- An asymmetric trace forces a physical two-exterior neighbor whose
inside part is contained in that trace. With the unique pair supplied by
saturation the same inside part must obey every asymmetric trace. -/
theorem exchange_witness {m p : ℕ} {M : Family m} {T r : Face m} {v w : Fin m}
    (hp : 1≤p) (degrees : ∀e∈M,e.card=p) (stop : Stopping M)
    (vt : v∉T) (wt : w∉T) (vw : v≠w)
    (left : r∈traces M p T v) (right : r∉traces M p T w) :
    ∃ s∈M, s \ T={v,w} ∧ s ∩ T⊆r := by
  classical
  obtain ⟨pow,old⟩ := Finset.mem_filter.mp left
  obtain ⟨rt,dr⟩ := Finset.mem_powersetCard.mp pow
  have vr : v∉r := fun h => vt (rt h)
  have wr : w∉r := fun h => wt (rt h)
  have owner : insert w r∉M := fun h => right (Finset.mem_filter.mpr ⟨pow,h⟩)
  have ws : w∉insert v r := by simp [vw.symm,wr]
  obtain ⟨s,sm,win,sub⟩ := stop (insert v r) old w ws
  have vin : v∈s := by
    by_contra off
    have inc : s⊆insert w r := by
      intro x hx
      rcases Finset.mem_insert.mp (sub hx) with xw | more
      · exact Finset.mem_insert.mpr (Or.inl xw)
      · exact Finset.mem_insert_of_mem ((Finset.mem_insert.mp more).resolve_left (fun eq => off (eq ▸ hx)))
    have eq := Finset.eq_of_subset_of_card_le inc (by rw [Finset.card_insert_of_notMem wr,dr,degrees s sm];omega)
    exact owner (eq ▸ sm)
  refine ⟨s,sm,?_,?_⟩
  · ext x
    simp only [Finset.mem_sdiff,Finset.mem_insert,Finset.mem_singleton]
    constructor
    · rintro ⟨sx,off⟩
      rcases Finset.mem_insert.mp (sub sx) with eq | more
      · exact Or.inr eq
      · exact Or.inl ((Finset.mem_insert.mp more).resolve_right (fun h => off (rt h)))
    · rintro (eq|eq)
      · exact eq ▸ ⟨vin,vt⟩
      · exact eq ▸ ⟨win,wt⟩
  · intro x hx
    obtain ⟨sx,tx⟩ := Finset.mem_inter.mp hx
    exact (Finset.mem_insert.mp ((Finset.mem_insert.mp (sub sx)).resolve_left (fun eq => wt (eq ▸ tx)))).resolve_left
      (fun eq => vt (eq ▸ tx))

end W112.TraceSaturation
