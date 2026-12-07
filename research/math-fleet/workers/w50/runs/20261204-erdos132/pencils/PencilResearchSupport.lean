import OMAReductions.R_erdos_132_R3_H2_R1
import Geometry
import Ranking

open scoped Classical
open Filter
open OMA.S_erdos_132 (rareDistances pairMultiplicity)
namespace PinnedPencils

noncomputable def lengths (A : Finset Plane) : Finset ℝ :=
  A.offDiag.image (fun p => dist p.1 p.2)

theorem length_mem {A : Finset Plane} {x y : Plane}
    (hx : x ∈ A) (hy : y ∈ A) (hxy : x ≠ y) : dist x y ∈ lengths A :=
  Finset.mem_image.mpr ⟨(x,y), Finset.mem_offDiag.mpr ⟨hx,hy,hxy⟩, rfl⟩

noncomputable def shell (A : Finset Plane) (o : Plane) (r : ℝ) : Finset Plane :=
  (A.erase o).filter (fun x => dist o x = r)

theorem shell_data {A : Finset Plane} {o x : Plane} {r : ℝ} (hx : x ∈ shell A o r) :
    x ∈ A ∧ x ≠ o ∧ dist o x = r := by
  obtain ⟨hx,hr⟩ := Finset.mem_filter.mp hx
  obtain ⟨hne,hA⟩ := Finset.mem_erase.mp hx
  exact ⟨hA,hne,hr⟩

noncomputable def extremes (K : ℕ) (A : Finset Plane) (o b : Plane) (T : Finset ℝ) :
    Finset Plane := T.biUnion (fun r => ends K (shell A o r) (angleKey o b))

theorem extremes_card (K : ℕ) {A : Finset Plane} {o b : Plane} (T : Finset ℝ)
    (lens : ∀ x ∈ A, dist b x ≤ dist o b) : (extremes K A o b T).card ≤ T.card * (2*K) := by
  classical
  have inj (r : ℝ) : Set.InjOn (angleKey o b) (shell A o r : Set Plane) := by
    intro x hx y hy hxy
    obtain ⟨hxA,hxo,hxr⟩ := shell_data hx
    obtain ⟨hyA,_,hyr⟩ := shell_data hy
    exact angleKey_inj hxo (hxr.trans hyr.symm) (lens x hxA) (lens y hyA) hxy
  calc
    (extremes K A o b T).card ≤ ∑ r ∈ T, (ends K (shell A o r) (angleKey o b)).card :=
      Finset.card_biUnion_le
    _ ≤ ∑ _r ∈ T, 2*K := Finset.sum_le_sum (fun r _ => card_ends_le _ _ _ (inj r))
    _ = T.card * (2*K) := by simp

theorem endpoint {K : ℕ} {A : Finset Plane} {o b v u : Plane} {T : Finset ℝ}
    (lens : ∀ x ∈ A, dist b x ≤ dist o b) (hu : u ∈ A) (hv : v ∈ A)
    (huc : u ≠ o) (hr : dist o u ∈ T)
    (outside : dist v u ∉ T) (rank : dist v u ∈ top K (lengths A)) :
    u ∈ extremes K A o b T := by
  classical
  have hvc : v ≠ o := by rintro rfl; exact outside hr
  let S := shell A o (dist o u)
  have hus : u ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨huc,hu⟩,rfl⟩
  have right : ∀ x ∈ S, ∀ y ∈ S, angleKey o b v ≤ angleKey o b x →
      angleKey o b x < angleKey o b y → dist v x < dist v y := by
    intro x hx y hy hxv hxy
    obtain ⟨hxA,hxo,hxr⟩ := shell_data hx
    obtain ⟨hyA,_,hyr⟩ := shell_data hy
    exact further_right hvc hxo (hxr.trans hyr.symm) (lens _ hv) (lens _ hxA) (lens _ hyA) hxv hxy
  have left : ∀ x ∈ S, ∀ y ∈ S, angleKey o b x ≤ angleKey o b v →
      angleKey o b y < angleKey o b x → dist v x < dist v y := by
    intro x hx y hy hxv hxy
    obtain ⟨hxA,hxo,hxr⟩ := shell_data hx
    obtain ⟨hyA,_,hyr⟩ := shell_data hy
    exact further_left hvc hxo (hxr.trans hyr.symm) (lens _ hv) (lens _ hxA) (lens _ hyA) hxv hxy
  have realises (x : Plane) (hx : x ∈ S) (hgt : dist v u < dist v x) :
      dist v x ∈ lengths A :=
    length_mem hv (shell_data hx).1 (dist_pos.mp (lt_of_le_of_lt dist_nonneg hgt))
  have injective : Set.InjOn (angleKey o b) (S : Set Plane) := by
    intro x hx y hy eq
    obtain ⟨hxA,hxo,hxr⟩ := shell_data hx
    obtain ⟨hyA,_,hyr⟩ := shell_data hy
    exact angleKey_inj hxo (hxr.trans hyr.symm) (lens _ hxA) (lens _ hyA) eq
  apply Finset.mem_biUnion.mpr
  refine ⟨dist o u,hr,?_⟩
  exact mem_ends_of_top hus injective (fun x hx y hy hcy hxy => left y hy x hx hcy hxy)
    right realises rank

end PinnedPencils
