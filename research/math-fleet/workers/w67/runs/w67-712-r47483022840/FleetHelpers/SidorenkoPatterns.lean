import FleetHelpers.RerootCount
import FleetHelpers.SidorenkoCover

/-! Counting cyclically forbidden colour assignments by their start and a qualifying local pattern. -/

namespace FleetHelpers.SidorenkoPatterns

open Finset FleetHelpers.SidorenkoCover FleetHelpers.RerootCount FleetHelpers.CyclicOccupancy

variable {m q : ℕ} [NeZero m] [NeZero q]

def liftPattern (hm : m ≤ q) (j : Fin q) (g : Fin (m+1) → Fin m) (i : Fin (m+1)) : Fin q :=
  Fin.castLE hm (g i) + j

theorem represent (hm : m ≤ q) (f : Fin (m+1) → Fin q) (missing : Missing (m+1) f univ) :
    ∃ j : Fin q, ∃ g : Fin (m+1) → Fin m, Qualifies g ∧ liftPattern hm j g = f := by
  obtain ⟨j,cover⟩ := missing
  have mp : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  have last := cover (Fin.last m) mp
  have whole : prefixSet univ f j m = univ := by
    apply eq_of_subset_of_card_le (subset_univ _)
    simp only [card_univ, Fintype.card_fin]
    exact Nat.succ_le_of_lt last
  have small (i : Fin (m+1)) : (f i-j).val < m := by
    have hi : i ∈ prefixSet univ f j m := whole.symm ▸ mem_univ i
    exact (mem_filter.mp hi).2
  let g : Fin (m+1) → Fin m := fun i => ⟨(f i-j).val,small i⟩
  refine ⟨j,g,?_,?_⟩
  · intro s hs
    have same : prefixSet univ g 0 s.val = prefixSet univ f j s.val := by
      ext i
      simp [prefixSet,g]
    have win := window_eq_card (univ : Finset (Fin (m+1))) g (0 : Fin m) s.val
      (show s.val ≤ m by omega)
    change window m (occupancy g) 0 s.val = _ at win
    rw [win,same]
    exact cover s hs
  · funext i
    have eq : Fin.castLE hm (g i) = f i-j := Fin.ext rfl
    simp only [liftPattern,eq,sub_add_cancel]

theorem bad_assignments_le (hm : m ≤ q) :
    (univ.filter (fun f : Fin (m+1) → Fin q => Missing (m+1) f univ)).card ≤ q*m^m := by
  let good := univ.filter (fun g : Fin (m+1) → Fin m => Qualifies g)
  let domain := (univ : Finset (Fin q)) ×ˢ good
  let img := domain.image (fun p => liftPattern hm p.1 p.2)
  have sub : univ.filter (fun f : Fin (m+1) → Fin q => Missing (m+1) f univ) ⊆ img := by
    intro f hf
    obtain ⟨j,g,hg,eq⟩ := represent hm f (mem_filter.mp hf).2
    exact mem_image.mpr ⟨(j,g),mem_product.mpr ⟨mem_univ _,mem_filter.mpr ⟨mem_univ _,hg⟩⟩,eq⟩
  have bound : img.card ≤ domain.card := card_image_le
  calc
    _ ≤ img.card := card_le_card sub
    _ ≤ domain.card := bound
    _ = q*m^m := by simp only [domain,good,card_product,card_univ,Fintype.card_fin,number_of_patterns]

end FleetHelpers.SidorenkoPatterns
