import Diagonal

/-! Translation of the opposite high squares, with exact physical footprints. -/
namespace Packing33Pilot.Diagonal
open OMA.S_oeis_a214294 Packing33Pilot

def shift (r0 c0 : Nat) (p : Cell) : Cell := (p.1-r0,p.2-c0)
def lift (r0 c0 : Nat) (p : Cell) : Cell := (r0+p.1,c0+p.2)
def shifted (F : Family) (r0 c0 : Nat) : Family :=
  F.image (fun s => s.image (shift r0 c0))

theorem shift_injective {r0 c0 : Nat} {p q : Cell}
    (pr : r0 ≤ p.1) (pc : c0 ≤ p.2) (qr : r0 ≤ q.1) (qc : c0 ≤ q.2)
    (eq : shift r0 c0 p = shift r0 c0 q) : p=q := by
  have x := congrArg Prod.fst eq
  have y := congrArg Prod.snd eq
  dsimp [shift] at x y
  exact Prod.ext (by omega) (by omega)

theorem shift_lift (r0 c0 : Nat) (p : Cell) : shift r0 c0 (lift r0 c0 p)=p := by
  rcases p with ⟨r,c⟩
  simp [shift,lift]

theorem shifted_shape {r0 c0 i j a b : Nat}
    (ri : r0 ≤ i) (cj : c0 ≤ j) (ha : a ≤ 1) (hb : b ≤ 1) :
    (vCells i j a b).image (shift r0 c0) = vCells (i-r0) (j-c0) a b := by
  ext p
  rcases p with ⟨r,c⟩
  rw [mem_shape ha hb]
  constructor
  · rintro hit
    obtain ⟨⟨u,v⟩,member,eq⟩ := Finset.mem_image.mp hit
    have bounds := (mem_shape ha hb).mp member
    have x := congrArg Prod.fst eq
    have y := congrArg Prod.snd eq
    dsimp [shift] at x y
    omega
  · intro bounds
    apply Finset.mem_image.mpr
    refine ⟨(r0+r,c0+c),(mem_shape ha hb).mpr ?_,?_⟩
    · omega
    · simp [shift]

def Box (r0 c0 side : Nat) (p : Cell) : Prop :=
  r0 ≤ p.1 ∧ p.1 < r0+side ∧ c0 ≤ p.2 ∧ p.2 < c0+side

theorem packing_shifted {F : Family} (valid : IsPacking 33 F) (r0 c0 side : Nat)
    (bound : ∀ s ∈ F, ∀ p ∈ s, Box r0 c0 side p) :
    IsPacking side (shifted F r0 c0) := by
  constructor
  · intro s hs
    obtain ⟨t,member,rfl⟩ := Finset.mem_image.mp hs
    obtain ⟨i,j,a,b,_,_,ha,hb,rfl⟩ := valid.1 t member
    have b0 := bound _ member (i,j+2*b) ((mem_shape ha hb).mpr (by omega))
    have b2 := bound _ member (i+2,j+2*b) ((mem_shape ha hb).mpr (by omega))
    have c0b := bound _ member (i+2*a,j) ((mem_shape ha hb).mpr (by omega))
    have c2 := bound _ member (i+2*a,j+2) ((mem_shape ha hb).mpr (by omega))
    dsimp [Box] at b0 b2 c0b c2
    rw [shifted_shape (by omega : r0 ≤ i) (by omega : c0 ≤ j) ha hb]
    exact ⟨i-r0,j-c0,a,b,by omega,by omega,ha,hb,rfl⟩
  · intro s hs t ht different
    obtain ⟨A,memberA,rfl⟩ := Finset.mem_image.mp hs
    obtain ⟨B,memberB,rfl⟩ := Finset.mem_image.mp ht
    have oldDifferent : A≠B := fun eq => different (congrArg (fun s => s.image (shift r0 c0)) eq)
    have oldDisjoint := valid.2 memberA memberB oldDifferent
    apply Finset.disjoint_left.mpr
    intro p left right
    obtain ⟨a,ha,ea⟩ := Finset.mem_image.mp left
    obtain ⟨b,hb,eb⟩ := Finset.mem_image.mp right
    have ba := bound A memberA a ha
    have bb := bound B memberB b hb
    have eq := shift_injective ba.1 ba.2.2.1 bb.1 bb.2.2.1 (ea.trans eb.symm)
    subst b
    exact Finset.disjoint_left.mp oldDisjoint ha hb

theorem shifted_coverage {F : Family} (r0 c0 side : Nat)
    (bound : ∀ s ∈ F, ∀ p ∈ s, Box r0 c0 side p)
    {p : Cell} (pr : r0 ≤ p.1) (pc : c0 ≤ p.2) :
    shift r0 c0 p ∈ covered (shifted F r0 c0) ↔ p ∈ covered F := by
  constructor
  · intro hit
    obtain ⟨s,member,cell⟩ := Finset.mem_biUnion.mp hit
    obtain ⟨t,original,rfl⟩ := Finset.mem_image.mp member
    obtain ⟨q,point,eq⟩ := Finset.mem_image.mp cell
    have bq := bound t original q point
    have qp := shift_injective bq.1 bq.2.2.1 pr pc eq
    exact Finset.mem_biUnion.mpr ⟨t,original,qp ▸ point⟩
  · intro hit
    obtain ⟨s,member,cell⟩ := Finset.mem_biUnion.mp hit
    exact Finset.mem_biUnion.mpr ⟨s.image (shift r0 c0),
      Finset.mem_image.mpr ⟨s,member,rfl⟩,Finset.mem_image.mpr ⟨p,cell,rfl⟩⟩

theorem ne_box {F : Family} (valid : IsPacking 33 F) :
    ∀ s ∈ neFamily F, ∀ p ∈ s, Box 0 17 16 p := by
  intro s member p cell
  have high := (Finset.mem_filter.mp member).2 p cell
  have on := covered_subset valid (Finset.mem_biUnion.mpr ⟨s,ne_subset F member,cell⟩)
  have dims := mem_board.mp on
  dsimp [Box,NE] at high ⊢
  omega

theorem sw_box {F : Family} (valid : IsPacking 33 F) :
    ∀ s ∈ swFamily F, ∀ p ∈ s, Box 17 0 16 p := by
  intro s member p cell
  have high := (Finset.mem_filter.mp member).2 p cell
  have on := covered_subset valid (Finset.mem_biUnion.mpr ⟨s,sw_subset F member,cell⟩)
  have dims := mem_board.mp on
  dsimp [Box,SW] at high ⊢
  omega

theorem ne_shifted_packing {F : Family} (valid : IsPacking 33 F) :
    IsPacking 16 (shifted (neFamily F) 0 17) :=
  packing_shifted (ne_packing valid) 0 17 16 (ne_box valid)

theorem sw_shifted_packing {F : Family} (valid : IsPacking 33 F) :
    IsPacking 16 (shifted (swFamily F) 17 0) :=
  packing_shifted (sw_packing valid) 17 0 16 (sw_box valid)

theorem low_ne_border {F : Family} (valid : IsPacking 33 F) {p : Cell}
    (hit : p ∈ covered (lowFamily F)) :
    p.2 < 19 ∨ 14 ≤ p.1 := by
  obtain ⟨s,member,cell⟩ := Finset.mem_biUnion.mp hit
  obtain ⟨original,q,qcell,low⟩ := Finset.mem_filter.mp member
  obtain ⟨i,j,a,b,_,_,ha,hb,rfl⟩ := valid.1 s original
  have pp := (mem_shape ha hb).mp cell
  have qp := (mem_shape ha hb).mp qcell
  dsimp [Low] at low
  omega

theorem low_sw_border {F : Family} (valid : IsPacking 33 F) {p : Cell}
    (hit : p ∈ covered (lowFamily F)) :
    p.1 < 19 ∨ 14 ≤ p.2 := by
  obtain ⟨s,member,cell⟩ := Finset.mem_biUnion.mp hit
  obtain ⟨original,q,qcell,low⟩ := Finset.mem_filter.mp member
  obtain ⟨i,j,a,b,_,_,ha,hb,rfl⟩ := valid.1 s original
  have pp := (mem_shape ha hb).mp cell
  have qp := (mem_shape ha hb).mp qcell
  dsimp [Low] at low
  omega

def nePre (F : Family) : Tile := ((covered (lowFamily F)).filter NE).image (shift 0 17)
def swPre (F : Family) : Tile := ((covered (lowFamily F)).filter SW).image (shift 17 0)

theorem mem_nePre {F : Family} {p : Cell} (high : NE p) :
    shift 0 17 p ∈ nePre F ↔ p ∈ covered (lowFamily F) := by
  constructor
  · intro hit
    obtain ⟨q,member,eq⟩ := Finset.mem_image.mp hit
    obtain ⟨covered,ne⟩ := Finset.mem_filter.mp member
    have qp := shift_injective (Nat.zero_le _) ne.2 (Nat.zero_le _) high.2 eq
    exact qp ▸ covered
  · intro hit
    exact Finset.mem_image.mpr ⟨p,Finset.mem_filter.mpr ⟨hit,high⟩,rfl⟩

theorem mem_swPre {F : Family} {p : Cell} (high : SW p) :
    shift 17 0 p ∈ swPre F ↔ p ∈ covered (lowFamily F) := by
  constructor
  · intro hit
    obtain ⟨q,member,eq⟩ := Finset.mem_image.mp hit
    obtain ⟨covered,sw⟩ := Finset.mem_filter.mp member
    have qp := shift_injective sw.1 (Nat.zero_le _) high.1 (Nat.zero_le _) eq
    exact qp ▸ covered
  · intro hit
    exact Finset.mem_image.mpr ⟨p,Finset.mem_filter.mpr ⟨hit,high⟩,rfl⟩

theorem exact_ne_vacancies {F : Family} (valid : IsPacking 33 F) {p : Cell}
    (on : p ∈ board 33) (high : NE p) :
    shift 0 17 p ∈ board 16 \ (nePre F ∪ covered (shifted (neFamily F) 0 17)) ↔
      p ∈ holes 33 F := by
  have dims := mem_board.mp on
  have shiftedOn : shift 0 17 p ∈ board 16 := by
    apply mem_board.mpr
    dsimp [shift,NE] at high ⊢
    constructor <;> omega
  simp only [Finset.mem_sdiff,shiftedOn,true_and,Finset.mem_union,not_or]
  rw [mem_nePre high,shifted_coverage 0 17 16 (ne_box valid) (Nat.zero_le _) high.2]
  exact (ne_holes valid high on).symm

theorem exact_sw_vacancies {F : Family} (valid : IsPacking 33 F) {p : Cell}
    (on : p ∈ board 33) (high : SW p) :
    shift 17 0 p ∈ board 16 \ (swPre F ∪ covered (shifted (swFamily F) 17 0)) ↔
      p ∈ holes 33 F := by
  have dims := mem_board.mp on
  have shiftedOn : shift 17 0 p ∈ board 16 := by
    apply mem_board.mpr
    dsimp [shift,SW] at high ⊢
    constructor <;> omega
  simp only [Finset.mem_sdiff,shiftedOn,true_and,Finset.mem_union,not_or]
  rw [mem_swPre high,shifted_coverage 17 0 16 (sw_box valid) high.1 (Nat.zero_le _)]
  exact (sw_holes valid high on).symm

end Packing33Pilot.Diagonal
