import GraphCore

/-! An almost common core in a stopping family is forced on the original
mesh. The threshold counts distinct physical ridges around one member. -/
namespace W112.CoreStability
open OMA.S_mo_364725 OMA.R_mo_364725_R2 W112.StoppingFamilies

theorem many_omitting {m p : ℕ} {M : Family m} {s : Face m} {u : Fin m}
    (stop : Stopping M) (hs : s∈M) (ds : s.card=p) (off : u∉s) :
    m-p ≤ (M.filter (fun t => u∉t)).card := by
  classical
  let W := sᶜ.erase u
  have outside {z : Fin m} (hz : z∈W) : z∉s := Finset.mem_compl.mp (Finset.mem_of_mem_erase hz)
  let f (z : Fin m) : Face m := if hz : z∈W then (stop s hs z (outside hz)).choose else s
  have spec (z : Fin m) (hz : z∈W) : f z∈M ∧ z∈f z ∧ f z⊆insert z s := by
    simpa only [f,dif_pos hz] using (stop s hs z (outside hz)).choose_spec
  have inj : Set.InjOn f (↑W : Set (Fin m)) := by
    intro z hz y hy eq
    have iz := (spec z hz).2.1
    rw [eq] at iz
    exact (Finset.mem_insert.mp ((spec y hy).2.2 iz)).resolve_right (outside hz)
  have noimage : s∉W.image f := by
    intro hi
    obtain ⟨z,hz,eq⟩ := Finset.mem_image.mp hi
    exact outside hz (eq ▸ (spec z hz).2.1)
  have inc : insert s (W.image f) ⊆ M.filter (fun t => u∉t) := by
    intro t ht
    rcases Finset.mem_insert.mp ht with eq | im
    · exact eq ▸ Finset.mem_filter.mpr ⟨hs,off⟩
    · obtain ⟨z,hz,eq⟩ := Finset.mem_image.mp im
      obtain ⟨old,_,sub⟩ := spec z hz
      have omit : u∉f z := fun present =>
        Finset.ne_of_mem_erase hz ((Finset.mem_insert.mp (sub present)).resolve_right off).symm
      exact eq ▸ Finset.mem_filter.mpr ⟨old,omit⟩
  have bound := Finset.card_le_card inc
  rw [Finset.card_insert_of_notMem noimage,Finset.card_image_of_injOn inj] at bound
  have uin : u∈sᶜ := Finset.mem_compl.mpr off
  have wc : W.card=m-p-1 := by simp [W,Finset.card_erase_of_mem uin,Finset.card_compl,ds]
  omega

/-- A proposed physical core with fewer than the codimension many
exceptions lies in every member of the stopping family. -/
theorem exact_core {m p : ℕ} {M : Family m} {K : Face m} (stop : Stopping M)
    (degrees : ∀s∈M,s.card=p) (few : (M.filter (fun s => ¬ K⊆s)).card < m-p) :
    ∀s∈M,K⊆s := by
  classical
  intro s hs u hu
  by_contra off
  have bound := many_omitting stop hs (degrees s hs) off
  have inc : M.filter (fun t => u∉t) ⊆ M.filter (fun t => ¬ K⊆t) := by
    intro t ht
    obtain ⟨old,absent⟩ := Finset.mem_filter.mp ht
    exact Finset.mem_filter.mpr ⟨old,fun sub => absent (sub hu)⟩
  have compare := Finset.card_le_card inc
  omega

end W112.CoreStability
