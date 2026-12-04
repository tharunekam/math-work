import DiagonalCounts
import Symmetry

/-! Two low corner families, their exact half-turn, and their shared physical tiles. -/
namespace Packing33Pilot.Diagonal
open OMA.S_oeis_a214294 Packing33Pilot Packing33Pilot.Symmetry

def turnPoint (p : Cell) : Cell := (32-p.1,32-p.2)

theorem turn_shape (i j a b : Nat) (hi : i+3≤33) (hj : j+3≤33)
    (ha : a≤1) (hb : b≤1) :
    (vCells i j a b).image turnPoint = vCells (30-i) (30-j) (1-a) (1-b) := by
  have ha' : 1-a≤1 := by omega
  have hb' : 1-b≤1 := by omega
  ext p
  rcases p with ⟨r,c⟩
  constructor
  · intro hit
    obtain ⟨⟨u,v⟩,cell,eq⟩ := Finset.mem_image.mp hit
    have bounds := (mem_shape ha hb).mp cell
    simp only [turnPoint,Prod.mk.injEq] at eq
    apply (mem_shape ha' hb').mpr
    omega
  · intro cell
    have bounds := (mem_shape ha' hb').mp cell
    refine Finset.mem_image.mpr ⟨(32-r,32-c),(mem_shape ha hb).mpr ?_,?_⟩
    · omega
    · apply Prod.ext
      · change 32-(32-r)=r
        omega
      · change 32-(32-c)=c
        omega

def turn : Reflection where
  point := turnPoint
  inside := by
    rintro ⟨r,c⟩ _
    apply mem_board.mpr
    dsimp [turnPoint]
    omega
  twice := by
    rintro ⟨r,c⟩ on
    have bounds := mem_board.mp on
    apply Prod.ext
    · change 32-(32-r)=r
      omega
    · change 32-(32-c)=c
      omega
  legal := by
    intro s legal
    obtain ⟨i,j,a,b,hi,hj,ha,hb,rfl⟩ := legal
    rw [turn_shape i j a b hi hj ha hb]
    exact ⟨30-i,30-j,1-a,1-b,by omega,by omega,by omega,by omega,rfl⟩

def nwFamily (F : Family) : Family :=
  F.filter (fun s => ∃ p∈s, p.1≤16 ∧ p.2≤16)
def seFamily (F : Family) : Family :=
  F.filter (fun s => ∃ p∈s, 16≤p.1 ∧ 16≤p.2)
def sharedFamily (F : Family) : Family := nwFamily F ∩ seFamily F

theorem nw_subset (F : Family) : nwFamily F⊆F := Finset.filter_subset _ _
theorem se_subset (F : Family) : seFamily F⊆F := Finset.filter_subset _ _

theorem low_union (F : Family) : lowFamily F=nwFamily F∪seFamily F := by
  ext s
  constructor
  · intro member
    obtain ⟨base,p,cell,low⟩ := Finset.mem_filter.mp member
    apply Finset.mem_union.mpr
    rcases low with nw|se
    · exact Or.inl (Finset.mem_filter.mpr ⟨base,p,cell,nw⟩)
    · exact Or.inr (Finset.mem_filter.mpr ⟨base,p,cell,se⟩)
  · intro member
    apply Finset.mem_filter.mpr
    rcases Finset.mem_union.mp member with nw|se
    · obtain ⟨base,p,cell,low⟩ := Finset.mem_filter.mp nw
      exact ⟨base,p,cell,Or.inl low⟩
    · obtain ⟨base,p,cell,high⟩ := Finset.mem_filter.mp se
      exact ⟨base,p,cell,Or.inr high⟩

theorem nw_turn (F : Family) :
    nwFamily (transform turn F)=transform turn (seFamily F) := by
  ext s
  constructor
  · intro member
    obtain ⟨transformed,q,cell,low⟩ := Finset.mem_filter.mp member
    obtain ⟨t,original,rfl⟩ := Finset.mem_image.mp transformed
    obtain ⟨p,pcell,rfl⟩ := Finset.mem_image.mp cell
    apply Finset.mem_image.mpr
    refine ⟨t,Finset.mem_filter.mpr ⟨original,p,pcell,?_⟩,rfl⟩
    dsimp [turn,turnPoint] at low
    omega
  · intro member
    obtain ⟨t,selected,rfl⟩ := Finset.mem_image.mp member
    obtain ⟨original,p,pcell,high⟩ := Finset.mem_filter.mp selected
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_image.mpr ⟨t,original,rfl⟩,turn.point p,
      Finset.mem_image.mpr ⟨p,pcell,rfl⟩,?_⟩
    dsimp [turn,turnPoint]
    omega

theorem se_turn (F : Family) :
    seFamily (transform turn F)=transform turn (nwFamily F) := by
  ext s
  constructor
  · intro member
    obtain ⟨transformed,q,cell,high⟩ := Finset.mem_filter.mp member
    obtain ⟨t,original,rfl⟩ := Finset.mem_image.mp transformed
    obtain ⟨p,pcell,rfl⟩ := Finset.mem_image.mp cell
    apply Finset.mem_image.mpr
    refine ⟨t,Finset.mem_filter.mpr ⟨original,p,pcell,?_⟩,rfl⟩
    dsimp [turn,turnPoint] at high
    omega
  · intro member
    obtain ⟨t,selected,rfl⟩ := Finset.mem_image.mp member
    obtain ⟨original,p,pcell,low⟩ := Finset.mem_filter.mp selected
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_image.mpr ⟨t,original,rfl⟩,turn.point p,
      Finset.mem_image.mpr ⟨p,pcell,rfl⟩,?_⟩
    dsimp [turn,turnPoint]
    omega

theorem nw_packing19 {F : Family} (valid : IsPacking 33 F) :
    IsPacking 19 (nwFamily F) := by
  constructor
  · intro s member
    obtain ⟨original,p,cell,low⟩ := Finset.mem_filter.mp member
    obtain ⟨i,j,a,b,_,_,ha,hb,rfl⟩ := valid.1 s original
    have bounds := (mem_shape ha hb).mp cell
    exact ⟨i,j,a,b,by omega,by omega,ha,hb,rfl⟩
  · intro s hs t ht different
    exact valid.2 (nw_subset F hs) (nw_subset F ht) different

theorem nw_coverage {F : Family} {p : Cell} (low : p.1≤16 ∧ p.2≤16) :
    p∈covered (nwFamily F) ↔ p∈covered F := by
  constructor
  · intro hit
    obtain ⟨s,member,cell⟩ := Finset.mem_biUnion.mp hit
    exact Finset.mem_biUnion.mpr ⟨s,nw_subset F member,cell⟩
  · intro hit
    obtain ⟨s,member,cell⟩ := Finset.mem_biUnion.mp hit
    exact Finset.mem_biUnion.mpr ⟨s,Finset.mem_filter.mpr ⟨member,p,cell,low⟩,cell⟩

theorem nw_holes17 (F : Family) :
    board 17 \ covered (nwFamily F)=nwHoles (holes 33 F) := by
  ext p
  constructor
  · intro free
    obtain ⟨on,away⟩ := Finset.mem_sdiff.mp free
    have dims := mem_board.mp on
    have low : p.1≤16 ∧ p.2≤16 := by omega
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_sdiff.mpr ⟨mem_board.mpr ⟨by omega,by omega⟩,?_⟩,dims⟩
    intro hit
    exact away ((nw_coverage low).mpr hit)
  · intro free
    obtain ⟨hole,dims⟩ := Finset.mem_filter.mp free
    apply Finset.mem_sdiff.mpr
    refine ⟨mem_board.mpr dims,?_⟩
    intro hit
    exact (Finset.mem_sdiff.mp hole).2 ((nw_coverage (by omega)).mp hit)

theorem rotated_nw_holes_card {F : Family} (valid : IsPacking 33 F) :
    (nwHoles (holes 33 (transform turn F))).card=(seHoles (holes 33 F)).card := by
  have eq := filtered_holes_card turn valid (fun p => p.1<17 ∧ p.2<17)
  change ((holes 33 (transform turn F)).filter (fun p => p.1<17 ∧ p.2<17)).card =
    ((holes 33 F).filter (fun p => 16≤p.1 ∧ 16≤p.2)).card
  rw [eq]
  congr 1
  ext p
  constructor
  · intro member
    obtain ⟨hp,hr,hc⟩ := Finset.mem_filter.mp member
    change 32-p.1<17 at hr
    change 32-p.2<17 at hc
    exact Finset.mem_filter.mpr ⟨hp,by omega,by omega⟩
  · intro member
    obtain ⟨hp,hr,hc⟩ := Finset.mem_filter.mp member
    apply Finset.mem_filter.mpr
    refine ⟨hp,?_⟩
    change 32-p.1<17 ∧ 32-p.2<17
    omega

/-- Central physical tile code, identical to the 36-bit catalogue port. -/
def centralTile (k : Fin 36) : Tile :=
  vCells (14+k.val/12) (14+(k.val/4)%3) ((k.val/2)%2) (k.val%2)

theorem central_legal (k : Fin 36) : centralTile k∈placements 33 := by
  have bound := k.isLt
  exact ⟨14+k.val/12,14+(k.val/4)%3,(k.val/2)%2,k.val%2,
    by omega,by omega,by omega,by omega,rfl⟩

theorem central_injective : Function.Injective centralTile := by
  intro k l eq
  have fields := anchor_orient_injective
    (by omega : (k.val/2)%2≤1) (by omega : k.val%2≤1)
    (by omega : (l.val/2)%2≤1) (by omega : l.val%2≤1) eq
  have kb := k.isLt
  have lb := l.isLt
  apply Fin.ext
  omega

theorem shared_representable {F : Family} (valid : IsPacking 33 F)
    {s : Tile} (member : s∈sharedFamily F) :
    ∃ k : Fin 36, centralTile k=s := by
  obtain ⟨nw,se⟩ := Finset.mem_inter.mp member
  obtain ⟨original,north⟩ := Finset.mem_filter.mp nw
  have south := (Finset.mem_filter.mp se).2
  obtain ⟨i,j,a,b,_,_,ha,hb,rfl⟩ := valid.1 s original
  have bounds := shared_anchors ha hb north south
  let v := 4*(3*(i-14)+(j-14))+2*a+b
  have bound : v<36 := by dsimp [v]; omega
  refine ⟨⟨v,bound⟩,?_⟩
  change vCells (14+v/12) (14+(v/4)%3) ((v/2)%2) (v%2)=vCells i j a b
  have ir : 14+v/12=i := by dsimp [v]; omega
  have jr : 14+(v/4)%3=j := by dsimp [v]; omega
  have ar : (v/2)%2=a := by dsimp [v]; omega
  have br : v%2=b := by dsimp [v]; omega
  rw [ir,jr,ar,br]

theorem central_turn (k : Fin 36) :
    (centralTile k).image turn.point=centralTile ⟨35-k.val,by omega⟩ := by
  have bound := k.isLt
  change (vCells (14+k.val/12) (14+(k.val/4)%3) ((k.val/2)%2) (k.val%2)).image turnPoint=_
  rw [turn_shape _ _ _ _ (by omega) (by omega) (by omega) (by omega)]
  change vCells (30-(14+k.val/12)) (30-(14+(k.val/4)%3)) (1-(k.val/2)%2) (1-k.val%2)=
    vCells (14+(35-k.val)/12) (14+((35-k.val)/4)%3) (((35-k.val)/2)%2) ((35-k.val)%2)
  congr 1 <;> omega

end Packing33Pilot.Diagonal
