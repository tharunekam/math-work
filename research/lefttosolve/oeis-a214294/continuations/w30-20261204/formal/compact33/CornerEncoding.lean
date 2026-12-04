import DiagonalCorners

/-! Exact finite indices for the two physical 17-square catalogues. -/
namespace Packing33Pilot.Diagonal
open OMA.S_oeis_a214294 Packing33Pilot

def cornerTile (k : Fin 1156) : Tile :=
  vCells (k.val/68) ((k.val/4)%17) ((k.val/2)%2) (k.val%2)
def cornerIds (F : Family) : Finset (Fin 1156) :=
  Finset.univ.filter (fun k => cornerTile k∈nwFamily F)
def cornerCover (T : Finset (Fin 1156)) : Tile := T.biUnion cornerTile

theorem corner_legal19 (k : Fin 1156) : cornerTile k∈placements 19 := by
  have bound := k.isLt
  exact ⟨k.val/68,(k.val/4)%17,(k.val/2)%2,k.val%2,
    by omega,by omega,by omega,by omega,rfl⟩

theorem corner_injective : Function.Injective cornerTile := by
  intro k l eq
  have fields := anchor_orient_injective
    (by omega : (k.val/2)%2≤1) (by omega : k.val%2≤1)
    (by omega : (l.val/2)%2≤1) (by omega : l.val%2≤1) eq
  have kb := k.isLt
  have lb := l.isLt
  apply Fin.ext
  omega

theorem corner_representable {s : Tile} (legal : s∈placements 19) :
    ∃ k : Fin 1156, cornerTile k=s := by
  obtain ⟨i,j,a,b,hi,hj,ha,hb,rfl⟩ := legal
  let v := 4*(17*i+j)+2*a+b
  have bound : v<1156 := by dsimp [v]; omega
  refine ⟨⟨v,bound⟩,?_⟩
  change vCells (v/68) ((v/4)%17) ((v/2)%2) (v%2)=vCells i j a b
  have ir : v/68=i := by dsimp [v]; omega
  have jr : (v/4)%17=j := by dsimp [v]; omega
  have ar : (v/2)%2=a := by dsimp [v]; omega
  have br : v%2=b := by dsimp [v]; omega
  rw [ir,jr,ar,br]

theorem mem_cornerIds (F : Family) (k : Fin 1156) :
    k∈cornerIds F ↔ cornerTile k∈nwFamily F := by
  simp only [cornerIds,Finset.mem_filter,Finset.mem_univ,true_and]

theorem corner_image {F : Family} (valid : IsPacking 33 F) :
    (cornerIds F).image cornerTile=nwFamily F := by
  ext s
  constructor
  · intro member
    obtain ⟨k,selected,rfl⟩ := Finset.mem_image.mp member
    exact (mem_cornerIds F k).mp selected
  · intro member
    obtain ⟨k,rfl⟩ := corner_representable ((nw_packing19 valid).1 s member)
    exact Finset.mem_image.mpr ⟨k,(mem_cornerIds F k).mpr member,rfl⟩

theorem corner_coverage {F : Family} (valid : IsPacking 33 F) :
    cornerCover (cornerIds F)=covered (nwFamily F) := by
  ext p
  constructor
  · intro hit
    obtain ⟨k,selected,cell⟩ := Finset.mem_biUnion.mp hit
    exact Finset.mem_biUnion.mpr ⟨cornerTile k,(mem_cornerIds F k).mp selected,cell⟩
  · intro hit
    obtain ⟨s,member,cell⟩ := Finset.mem_biUnion.mp hit
    obtain ⟨k,rfl⟩ := corner_representable ((nw_packing19 valid).1 s member)
    exact Finset.mem_biUnion.mpr ⟨k,(mem_cornerIds F k).mpr member,cell⟩

theorem corner_pairwise {F : Family} (valid : IsPacking 33 F) :
    (cornerIds F : Set (Fin 1156)).PairwiseDisjoint cornerTile := by
  intro k hk l hl different
  have first := nw_subset F ((mem_cornerIds F k).mp hk)
  have second := nw_subset F ((mem_cornerIds F l).mp hl)
  exact valid.2 first second (fun eq => different (corner_injective eq))

theorem corner_touches {F : Family} {k : Fin 1156} (selected : k∈cornerIds F) :
    ∃ p∈cornerTile k, p∈board 17 := by
  obtain ⟨_,p,cell,low⟩ := Finset.mem_filter.mp ((mem_cornerIds F k).mp selected)
  exact ⟨p,cell,mem_board.mpr ⟨by omega,by omega⟩⟩

theorem corner_holes {F : Family} (valid : IsPacking 33 F) :
    board 17 \ cornerCover (cornerIds F)=nwHoles (holes 33 F) := by
  rw [corner_coverage valid,nw_holes17]

def cornerSharedCode (k : Fin 1156) : Nat :=
  4*(3*(k.val/68-14)+((k.val/4)%17-14))+2*((k.val/2)%2)+(k.val%2)

theorem corner_shared_bound {k : Fin 1156}
    (row : 14≤k.val/68) (col : 14≤(k.val/4)%17) :
    cornerSharedCode k<36 := by
  have bound := k.isLt
  dsimp [cornerSharedCode]
  omega

theorem corner_shared_tile {k : Fin 1156}
    (row : 14≤k.val/68) (col : 14≤(k.val/4)%17) :
    cornerTile k=centralTile ⟨cornerSharedCode k,corner_shared_bound row col⟩ := by
  have bound := k.isLt
  have ir : 14+cornerSharedCode k/12=k.val/68 := by dsimp [cornerSharedCode]; omega
  have jr : 14+(cornerSharedCode k/4)%3=(k.val/4)%17 := by dsimp [cornerSharedCode]; omega
  have ar : (cornerSharedCode k/2)%2=(k.val/2)%2 := by dsimp [cornerSharedCode]; omega
  have br : cornerSharedCode k%2=k.val%2 := by dsimp [cornerSharedCode]; omega
  change vCells (k.val/68) ((k.val/4)%17) ((k.val/2)%2) (k.val%2)=
    vCells (14+cornerSharedCode k/12) (14+(cornerSharedCode k/4)%3)
      ((cornerSharedCode k/2)%2) (cornerSharedCode k%2)
  rw [ir,jr,ar,br]

theorem selected_shared_bounds {F : Family} {k : Fin 1156}
    (selected : k∈cornerIds F)
    (south : ∃ p∈cornerTile k, 16≤p.1 ∧ 16≤p.2) :
    14≤k.val/68 ∧ 14≤(k.val/4)%17 := by
  have north := (Finset.mem_filter.mp ((mem_cornerIds F k).mp selected)).2
  have bounds := shared_anchors
    (by omega : (k.val/2)%2≤1) (by omega : k.val%2≤1) north south
  exact ⟨bounds.1,bounds.2.2.1⟩

theorem corner_shared_member {F : Family} {k : Fin 1156}
    (selected : k∈cornerIds F)
    (south : ∃ p∈cornerTile k, 16≤p.1 ∧ 16≤p.2) :
    ∃ d : Fin 36, d.val=cornerSharedCode k ∧ centralTile d∈sharedFamily F := by
  obtain ⟨row,col⟩ := selected_shared_bounds selected south
  let d : Fin 36 := ⟨cornerSharedCode k,corner_shared_bound row col⟩
  refine ⟨d,rfl,?_⟩
  have same : cornerTile k=centralTile d := corner_shared_tile row col
  rw [←same]
  have northwest := (mem_cornerIds F k).mp selected
  exact Finset.mem_inter.mpr ⟨northwest,
    Finset.mem_filter.mpr ⟨nw_subset F northwest,south⟩⟩

end Packing33Pilot.Diagonal
