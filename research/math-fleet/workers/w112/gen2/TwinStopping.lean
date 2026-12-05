import StoppingFamilies

/-! Exact substitution of repeated vertices forced by a small budget of faces
meeting a vertex class twice. All witnesses are physical faces. -/
namespace W112.TwinStopping
open OMA.R_mo_364725_R2 W112.StoppingFamilies W112.SecondWeight

def crowded {m : ℕ} (M : Family m) (G : Face m) : Family m :=
  M.filter (fun s => 2 ≤ (s ∩ G).card)

private theorem distinct_neighbors {m : ℕ} {Q : Family m} {s W : Face m}
    (old : s∈Q) (outside : ∀z∈W,z∉s)
    (witness : ∀z∈W,∃t∈Q,z∈t ∧ t⊆insert z s) : W.card+1≤Q.card := by
  classical
  let f (z : Fin m) : Face m := if hz : z∈W then (witness z hz).choose else s
  have spec (z : Fin m) (hz : z∈W) : f z∈Q ∧ z∈f z ∧ f z⊆insert z s := by
    simpa only [f,dif_pos hz] using (witness z hz).choose_spec
  have inj : Set.InjOn f (↑W : Set (Fin m)) := by
    intro z hz y hy eq
    have iz := (spec z hz).2.1
    rw [eq] at iz
    exact (Finset.mem_insert.mp ((spec y hy).2.2 iz)).resolve_right (outside z hz)
  have noimage : s∉W.image f := by
    intro hi
    obtain ⟨z,hz,eq⟩ := Finset.mem_image.mp hi
    exact outside z hz (eq ▸ (spec z hz).2.1)
  have inc : insert s (W.image f) ⊆ Q := by
    intro t ht
    rcases Finset.mem_insert.mp ht with eq | im
    · exact eq ▸ old
    · obtain ⟨z,hz,eq⟩ := Finset.mem_image.mp im
      exact eq ▸ (spec z hz).1
  have bound := Finset.card_le_card inc
  rwa [Finset.card_insert_of_notMem noimage,Finset.card_image_of_injOn inj] at bound

private theorem neighbor_inter {m : ℕ} {s t G : Face m} {z : Fin m}
    (equal : s.card=t.card) (outside : z∉s) (inside : z∈t) (sub : t⊆insert z s) :
    (s∩G).card ≤ (t∩G).card+1 ∧ (z∈G → (s∩G).card≤(t∩G).card) := by
  classical
  have singleton : t \ s={z} := by
    ext x
    simp only [Finset.mem_sdiff,Finset.mem_singleton]
    exact ⟨fun h => (Finset.mem_insert.mp (sub h.1)).resolve_right h.2,
      fun eq => eq ▸ ⟨inside,outside⟩⟩
  have a := Finset.card_sdiff_add_card_inter t s
  have b := Finset.card_sdiff_add_card_inter s t
  rw [singleton,Finset.card_singleton,Finset.inter_comm t s] at a
  have one : (s \ t).card=1 := by omega
  have inc : (s∩G) \ (t∩G) ⊆ s \ t := by
    intro x hx
    obtain ⟨sg,no⟩ := Finset.mem_sdiff.mp hx
    obtain ⟨xs,xg⟩ := Finset.mem_inter.mp sg
    exact Finset.mem_sdiff.mpr ⟨xs,fun h => no (Finset.mem_inter.mpr ⟨h,xg⟩)⟩
  have le_ := Finset.card_le_card inc
  have old := Finset.card_sdiff_add_card_inter (s∩G) (t∩G)
  have new_ := Finset.card_sdiff_add_card_inter (t∩G) (s∩G)
  rw [Finset.inter_comm (t∩G) (s∩G)] at new_
  refine ⟨by omega,?_⟩
  intro zg
  have pos := Finset.card_pos.mpr (show ((t∩G) \ (s∩G)).Nonempty from
    ⟨z,Finset.mem_sdiff.mpr ⟨Finset.mem_inter.mpr ⟨inside,zg⟩,
      fun h => outside (Finset.mem_inter.mp h).1⟩⟩)
  omega

/-- Fewer than |G|−1 faces containing two vertices of G force no such
faces whenever |G| is at most the codimension plus two. -/
theorem no_double {m p : ℕ} {M : Family m} {G : Face m} (stop : Stopping M)
    (degrees : ∀s∈M,s.card=p) (size : G.card≤ m-p+2)
    (few : (crowded M G).card<G.card-1) : ∀s∈M,(s∩G).card≤1 := by
  classical
  intro s hs
  by_contra! big
  have qs : s∈crowded M G := Finset.mem_filter.mpr ⟨hs,by omega⟩
  by_cases two : (s∩G).card=2
  · have bound := distinct_neighbors (W:=G \ s) qs (fun _ h => (Finset.mem_sdiff.mp h).2) (by
      intro z hz
      obtain ⟨zg,zs⟩ := Finset.mem_sdiff.mp hz
      obtain ⟨t,ht,zt,sub⟩ := stop s hs z zs
      have keep := (neighbor_inter (G:=G) ((degrees s hs).trans (degrees t ht).symm) zs zt sub).2 zg
      exact ⟨t,Finset.mem_filter.mpr ⟨ht,by omega⟩,zt,sub⟩)
    have card := Finset.card_sdiff_add_card_inter G s
    rw [Finset.inter_comm G s] at card
    omega
  · have bound := distinct_neighbors (W:=sᶜ) qs (fun _ h => Finset.mem_compl.mp h) (by
      intro z hz
      have off := Finset.mem_compl.mp hz
      obtain ⟨t,ht,zt,sub⟩ := stop s hs z off
      have keep := (neighbor_inter (G:=G) ((degrees s hs).trans (degrees t ht).symm) off zt sub).1
      exact ⟨t,Finset.mem_filter.mpr ⟨ht,by omega⟩,zt,sub⟩)
    rw [Finset.card_compl,Fintype.card_fin,degrees s hs] at bound
    omega

/-- When a stopping family contains no pair of group vertices, every
single-group member is closed under substitution by another group vertex. -/
theorem substitute {m p : ℕ} {M : Family m} {G s : Face m} {w z : Fin m}
    (stop : Stopping M) (degrees : ∀t∈M,t.card=p) (single : ∀t∈M,(t∩G).card≤1)
    (hs : s∈M) (wg : w∈G) (ws : w∈s) (zg : z∈G) (zs : z∉s) :
    insert z (s.erase w)∈M := by
  classical
  obtain ⟨t,ht,zt,sub⟩ := stop s hs z zs
  have wz : w≠z := fun eq => zs (eq ▸ ws)
  have wt : w∉t := by
    intro present
    have pair : ({w,z} : Face m)⊆t∩G := Finset.insert_subset
      (Finset.mem_inter.mpr ⟨present,wg⟩)
      (Finset.singleton_subset_iff.mpr (Finset.mem_inter.mpr ⟨zt,zg⟩))
    have card := Finset.card_le_card pair
    rw [Finset.card_pair wz] at card
    have upper := single t ht
    omega
  have inc : t⊆insert z (s.erase w) := by
    intro x hx
    rcases Finset.mem_insert.mp (sub hx) with eq|xs
    · exact Finset.mem_insert.mpr (Or.inl eq)
    · exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨fun eq => wt (eq ▸ hx),xs⟩)
  have bound := Finset.card_insert_le z (s.erase w)
  rw [Finset.card_erase_of_mem ws,degrees s hs] at bound
  have positive := Finset.card_pos.mpr (show s.Nonempty from ⟨w,ws⟩)
  have eq := Finset.eq_of_subset_of_card_le inc (by rw [degrees t ht];have ds := degrees s hs;omega)
  exact eq ▸ ht

end W112.TwinStopping
