import TraceExceptional

/-! At tight three-density with small exterior labels, every actual missing
ridge contains one common codimension-two face. -/
namespace W112.TraceSmall
open OMA.R_mo_364725_R2 W112.SecondWeight W112.StoppingFamilies W112.TraceSaturation

def marked {m : ℕ} (M : Family m) (T : Face m) : Face m :=
  T.filter (fun x => T.erase x∈M)

theorem marked_count {m p : ℕ} {M : Family m} {T : Face m}
    (degrees : ∀ s∈M,s.card=p) (dt : T.card=p+1) :
    (M.filter (· ⊆ T)).card=(marked M T).card := by
  classical
  have layer : (Finset.univ.filter (fun s : Face m => s.card=p ∧ s∉Mᶜ))=M := by
    ext s
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_compl,not_not]
    exact ⟨And.right,fun h => ⟨degrees s h,h⟩⟩
  have cnt := missing_facet_count Mᶜ T dt
  rw [layer] at cnt
  simpa only [marked,Finset.mem_compl,not_not] using cnt

/-- Original p-ridges over a varying collection of size-two labels share
a common (p−2)-face in the exact three-density case. -/
theorem common_core_of_small {m p : ℕ} {M : Family m} {T : Face m}
    (hp : 2≤p) (dt : T.card=p+1) (degrees : ∀s∈M,s.card=p) (stop : Stopping M)
    (three : (M.filter (· ⊆ T)).card=3)
    (two : ∀w∈Tᶜ,(traces M p T w).card=2)
    (allPairs : pairs M T=W112.TraceBudget.unlike Tᶜ (traces M p T) (pairs M T))
    (fewOutside : ∀ s∈M,(s \ T).card≤2)
    (uniquePair : Set.InjOn (fun s : Face m => s \ T)
      (↑(M.filter (fun s => (s \ T).card=2)) : Set (Face m))) :
    ∃ F : Face m,F.card+2=p ∧ ∀s∈M,F⊆s := by
  classical
  let A := marked M T
  let F := T \ A
  have aCard : A.card=3 := (marked_count degrees dt).symm.trans three
  have inT : A⊆T := Finset.filter_subset _ _
  have size : F.card+2=p := by
    change (T \ A).card+2=p
    rw [Finset.card_sdiff_of_subset inT,dt,aCard]
    omega
  have outside (x : Fin m) (xf : x∈F) : x∈T ∧ T.erase x∉M := by
    obtain ⟨xt,xa⟩ := Finset.mem_sdiff.mp xf
    exact ⟨xt,fun h => xa (Finset.mem_filter.mpr ⟨xt,h⟩)⟩
  have zeroCore (s : Face m) (hs : s∈M) (st : s⊆T) : F⊆s := by
    intro x xf
    by_contra xs
    obtain ⟨xt,no⟩ := outside x xf
    have eq := Finset.eq_of_subset_of_card_le
      (show s⊆T.erase x from fun y hy => Finset.mem_erase.mpr ⟨fun e => xs (e ▸ hy),st hy⟩)
      (by rw [Finset.card_erase_of_mem xt,dt,degrees s hs];omega)
    exact no (eq ▸ hs)
  have weak (e : Face m) (he : e∈M) (w : Fin m) (we : w∉e) :
      ∃t∈M,t≠e ∧ t⊆insert w e := by
    obtain ⟨t,ht,wt,ts⟩ := stop e he w we
    exact ⟨t,ht,fun eq => we (eq ▸ wt),ts⟩
  have traceCore (w : Fin m) (hw : w∈Tᶜ) (r : Face m) (hr : r∈traces M p T w) : F⊆r := by
    have parents := parents_selected hp degrees weak (Finset.mem_compl.mp hw) dt three (two w hw) hr
    obtain ⟨rt,_⟩ := Finset.mem_powersetCard.mp (Finset.mem_filter.mp hr).1
    intro x xf
    by_contra xr
    obtain ⟨xt,no⟩ := outside x xf
    have sub : r⊆T.erase x := fun y hy => Finset.mem_erase.mpr ⟨fun eq => xr (eq ▸ hy),rt hy⟩
    have parent : T.erase x∈(T.powersetCard p).filter (r ⊆ ·) :=
      Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.erase_subset _ _,by
        rw [Finset.card_erase_of_mem xt,dt];omega⟩,sub⟩
    exact no (Finset.mem_filter.mp (parents parent)).1
  refine ⟨F,size,?_⟩
  intro s hs
  by_cases zero : s⊆T
  · exact zeroCore s hs zero
  have nonzero : (s \ T).Nonempty := by
    obtain ⟨x,xs,xt⟩ := Finset.not_subset.mp zero
    exact ⟨x,Finset.mem_sdiff.mpr ⟨xs,xt⟩⟩
  by_cases one : (s \ T).card=1
  · obtain ⟨w,foot⟩ := Finset.card_eq_one.mp one
    have win : w∈s \ T := foot ▸ Finset.mem_singleton_self w
    obtain ⟨ws,wt⟩ := Finset.mem_sdiff.mp win
    have rt : s.erase w⊆T := by
      intro x hx
      by_contra xt
      have xm := Finset.mem_sdiff.mpr ⟨Finset.mem_of_mem_erase hx,xt⟩
      rw [foot] at xm
      exact (Finset.ne_of_mem_erase hx) (Finset.mem_singleton.mp xm)
    have tr : s.erase w∈traces M p T w := Finset.mem_filter.mpr
      ⟨Finset.mem_powersetCard.mpr ⟨rt,by rw [Finset.card_erase_of_mem ws,degrees s hs]⟩,
        by simpa only [Finset.insert_erase ws] using hs⟩
    exact (traceCore w (Finset.mem_compl.mpr wt) _ tr).trans (Finset.erase_subset _ _)
  · have cap := fewOutside s hs
    have nz := Finset.card_pos.mpr nonzero
    have twoOut : (s \ T).card=2 := by omega
    have se : s∈M.filter (fun e => (e \ T).card=2) := Finset.mem_filter.mpr ⟨hs,twoOut⟩
    have listed : s \ T∈pairs M T := Finset.mem_image.mpr ⟨s,se,rfl⟩
    rw [allPairs] at listed
    simp only [W112.TraceBudget.unlike,Finset.mem_filter] at listed
    obtain ⟨v,hv,w,hw,diff,foot⟩ := listed.2
    have vw : v≠w := fun eq => diff (eq ▸ rfl)
    have asym (i j : Fin m) (hi : i∈Tᶜ) (hj : j∈Tᶜ) (ne : traces M p T i≠traces M p T j) :
        ∃ r∈traces M p T i,r∉traces M p T j := by
      apply Finset.not_subset.mp
      intro inc
      exact ne (Finset.eq_of_subset_of_card_le inc (by rw [two i hi,two j hj]))
    obtain ⟨r,rv,rw_⟩ := asym v w hv hw diff
    obtain ⟨q,qw,qv⟩ := asym w v hw hv diff.symm
    have rq : r≠q := fun eq => rw_ (eq ▸ qw)
    have inside (i j : Fin m) (hi : i∈Tᶜ) (hj : j∈Tᶜ) (ij : i≠j)
        (r0 : Face m) (ri : r0∈traces M p T i) (rj : r0∉traces M p T j)
        (eq : s \ T={i,j}) : s∩T⊆r0 := by
      obtain ⟨t,tm,tf,int_⟩ := exchange_witness (by omega) degrees stop
        (Finset.mem_compl.mp hi) (Finset.mem_compl.mp hj) ij ri rj
      have te : t∈M.filter (fun e => (e \ T).card=2) :=
        Finset.mem_filter.mpr ⟨tm,by rw [tf,Finset.card_pair ij]⟩
      exact uniquePair te se (tf.trans eq.symm) ▸ int_
    have small : s∩T⊆r∩q := Finset.subset_inter (inside v w hv hw vw r rv rw_ foot)
      (inside w v hw hv vw.symm q qw qv (by rw [Finset.pair_comm w v];exact foot))
    have shared : F⊆r∩q := Finset.subset_inter (traceCore v hv r rv) (traceCore w hw q qw)
    have dr := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp rv).1).2
    have dq := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp qw).1).2
    have interlt : (r∩q).card<r.card := by
      apply Finset.card_lt_card
      refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.inter_subset_left,?_⟩
      intro eq
      have inc : r⊆q := eq ▸ Finset.inter_subset_right
      exact rq (Finset.eq_of_subset_of_card_le inc (by omega))
    have meet := Finset.card_sdiff_add_card_inter s T
    rw [twoOut,degrees s hs] at meet
    have eq := Finset.eq_of_subset_of_card_le small (by omega)
    exact shared.trans (eq ▸ Finset.inter_subset_left)

end W112.TraceSmall
