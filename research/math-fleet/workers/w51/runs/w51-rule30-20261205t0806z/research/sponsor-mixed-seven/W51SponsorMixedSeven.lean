import Ruliology.CellularAutomata.Rule30ShieldDiodeMixtures

/-! A six-site invariant excludes every periodic mixture of 0·1^q and
1111·0^q·10, independently for q=7 or q≥9. The sponsor's finite-strip
and masked-Jen theorem converts the captured rightward observation
into a contradiction for every initial row with a leftmost black cell. -/
namespace W51.SponsorMixedSeven

open Ruliology.CellularAutomata
open Rule30FastImage (fimage)
open Rule30StripCertificates (fullSet)
open Rule30FiniteStrips
open Rule30ShieldDiodeMixtures

inductive Tile
  | dark (q : Nat)
  | light (q : Nat)

def valid : Tile → Prop
  | .dark q | .light q => q=7 ∨ 9≤q

def bits : Tile → List Bool
  | .dark q => [false] ++ List.replicate q true
  | .light q => (List.replicate 4 true ++ List.replicate q false) ++ [true,false]

private def checks (S D A B : Nat) : Prop :=
  fsub (fimageW 6 (bits (.dark 7)) S) D=true ∧
  fsub (fimageW 6 (List.replicate 9 true) (fimage 6 false S)) A=true ∧
  fsub (fimage 6 true A) A=true ∧ fsub A D=true ∧
  fsub (fimageW 6 (bits (.light 7)) S) D=true ∧
  fsub (fimageW 6 (List.replicate 9 false) (fimageW 6 (List.replicate 4 true) S)) B=true ∧
  fsub (fimage 6 false B) B=true ∧ fsub (fimageW 6 [true,false] B) D=true

private theorem maps (S D A B : Nat) (ok : checks S D A B) (tile : Tile) (good : valid tile) :
    BlockMaps 6 S D (bits tile) := by
  obtain ⟨a7,a9,ac,ad,b7,b9,bc,bd⟩ := ok
  cases tile with
  | dark q =>
    rcases good with rfl | big
    · exact blockMaps_of_fsub a7
    · have startBlock : BlockMaps 6 S (fimage 6 false S) [false] :=
        blockMaps_of_fsub (fsub_self _)
      exact blockMaps_append startBlock
        (blockMaps_weaken (fsub_self _) ad (blockMaps_replicate_ge big a9 ac))
  | light q =>
    rcases good with rfl | big
    · exact blockMaps_of_fsub b7
    · have startBlock : BlockMaps 6 S (fimageW 6 (List.replicate 4 true) S) (List.replicate 4 true) :=
        blockMaps_of_fsub (fsub_self _)
      exact blockMaps_append (blockMaps_append startBlock (blockMaps_replicate_ge big b9 bc))
        (blockMaps_of_fsub bd)

private def middle : Nat := 0xd6efc4efde67cccf
private def basin : Nat := 0x4445444544454445

private theorem initial_checks : checks (fullSet 6) middle 0x4444444444044444 0xa869306ba168322b := by unfold checks; decide +kernel
private theorem middle_checks : checks middle basin 0x4444444444044444 0x2028202820202028 := by unfold checks; decide +kernel
private theorem basin_checks : checks basin basin 0x4444444444044444 0x2028202820202028 := by unfold checks; decide +kernel
private theorem basin_sub : fsub basin middle=true := by decide +kernel

private theorem first_map (t : Tile) (v : valid t) : BlockMaps 6 (fullSet 6) middle (bits t) :=
  maps _ _ _ _ initial_checks t v
private theorem second_map (t : Tile) (v : valid t) : BlockMaps 6 middle basin (bits t) :=
  maps _ _ _ _ middle_checks t v
private theorem stable_map (t : Tile) (v : valid t) : BlockMaps 6 basin basin (bits t) :=
  maps _ _ _ _ basin_checks t v

private theorem deterministic (tile : Tile) (good : valid tile) : BlockDet 6 basin basin (bits tile) := by
  obtain ⟨a7,a9,ac,ad,b7,b9,bc,bd⟩ := basin_checks
  cases tile with
  | dark q =>
    rcases good with rfl | big
    · exact blockDet_of_funiqueW (by decide) a7 (by decide +kernel)
    · have startBlock : BlockDet 6 basin (fimage 6 false basin) [false] :=
        blockDet_of_funiqueW (by decide) (fsub_self _) (by decide +kernel)
      have tail := blockDet_replicate_true_ge big a9 ac
      obtain ⟨profile,h⟩ := blockDet_append startBlock tail
      refine ⟨profile,fun x i t r he hr reads => ?_⟩
      obtain ⟨⟨z,enc,inside⟩,law⟩ := h x i t r he hr reads
      exact ⟨⟨z,enc,fsub_spec ad inside⟩,law⟩
  | light q =>
    rcases good with rfl | big
    · exact blockDet_of_funiqueW (by decide) b7 (by decide +kernel)
    · have startBlock : BlockDet 6 basin (fimageW 6 (List.replicate 4 true) basin) (List.replicate 4 true) :=
        blockDet_of_funiqueW (by decide) (fsub_self _) (by decide +kernel)
      have pad := blockDet_replicate_false_ge (by decide : 1≤6) big b9
        (by decide +kernel) bc (by decide +kernel)
      exact blockDet_append (blockDet_append startBlock pad)
        (blockDet_of_funiqueW (by decide) bd (by decide +kernel))

private theorem maps_list {S : Nat} (tiles : List Tile) (good : ∀ v∈tiles, valid v)
    (one : ∀ v, valid v → BlockMaps 6 S S (bits v)) :
    BlockMaps 6 S S (tiles.map bits).flatten := by
  induction tiles with
  | nil =>
    intro x i t r enc member _
    exact ⟨r,by simpa using enc,member⟩
  | cons t rest ih =>
    exact blockMaps_append (one t (good t (by simp))) (ih (fun u mem => good u (by simp [mem])))

private theorem word_positive (tiles : List Tile) (ne : tiles≠[]) : 0<(tiles.map bits).flatten.length := by
  cases tiles with
  | nil => contradiction
  | cons w rest => cases w <;> simp [bits] <;> omega

theorem excluded_with_left_edge (x : Int → Bool) (lo i : Int) (edge : x lo=true)
    (vacuum : ∀ j, j<lo → x j=false) (tiles : List Tile) (ne : tiles≠[])
    (good : ∀ v∈tiles, valid v) :
    ¬ Rule30FiniteStrips.EventuallyWord x i (tiles.map bits).flatten := by
  have det := blockDet_flatten (K:=6) (B:=basin) (tiles.map bits) (fun w member => by
    obtain ⟨v,mem,rfl⟩ := List.mem_map.mp member
    exact deterministic v (good v mem))
  have cap₁ : BlockMaps 6 (fullSet 6) middle (tiles.map bits).flatten := by
    cases tiles with
    | nil => contradiction
    | cons t rest =>
      exact blockMaps_append (first_map t (good t (by simp)))
        (maps_list rest (fun u mem => good u (by simp [mem])) (fun v hv =>
          blockMaps_weaken (fsub_self _) basin_sub (second_map v hv)))
  have cap₂ : BlockMaps 6 middle basin (tiles.map bits).flatten := by
    cases tiles with
    | nil => contradiction
    | cons t rest =>
      exact blockMaps_append (second_map t (good t (by simp)))
        (maps_list rest (fun u mem => good u (by simp [mem])) stable_map)
  have captured : BlockMaps 6 (fullSet 6) basin (List.replicate 2 (tiles.map bits).flatten).flatten := by
    simpa only [List.replicate_succ,List.replicate_zero,List.flatten_cons,List.flatten_nil,List.append_nil]
      using blockMaps_append cap₁ cap₂
  exact not_eventuallyWord_of_capture_and_det edge vacuum i (word_positive tiles ne) captured det

theorem singleton_excluded (tiles : List Tile) (ne : tiles≠[]) (good : ∀ v∈tiles, valid v) :
    ¬ Rule30StripCertificates.EventuallyWord (tiles.map bits).flatten :=
  not_eventuallyWord_center_of_leftFinite fun x lo edge vacuum i =>
    excluded_with_left_edge x lo i edge vacuum tiles ne good

/-- A concrete primitive length-21 center word in the mixture family. -/
theorem period21 :
    ¬ Rule30StripCertificates.EventuallyWord (bits (.dark 7) ++ bits (.light 7)) := by
  have result := singleton_excluded [.dark 7,.light 7] (by decide) (by
    intro v member
    simp only [List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl | rfl <;> exact Or.inl rfl)
  simpa only [List.map_cons,List.map_nil,List.flatten_cons,List.flatten_nil,List.append_nil] using result

#print axioms excluded_with_left_edge
#print axioms singleton_excluded
#print axioms period21
end W51.SponsorMixedSeven
