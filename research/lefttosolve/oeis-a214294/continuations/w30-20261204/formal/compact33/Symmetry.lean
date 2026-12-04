import Compact33

/-! Exact physical symmetries of the registered board. Maps act on every tile
and every covered cell; no orbit quotient or symmetry restriction is introduced. -/
namespace Packing33Pilot.Symmetry
open OMA.S_oeis_a214294

theorem legal_subset {s : Tile} (hs : s ∈ placements 33) : s ⊆ board 33 := by
  obtain ⟨i,j,a,b,hi,hj,ha,hb,rfl⟩ := hs
  rintro ⟨r,c⟩ hp
  have h := (mem_shape ha hb).mp hp
  apply mem_board.mpr
  dsimp
  omega

structure Reflection where
  point : Cell → Cell
  inside : ∀ p ∈ board 33, point p ∈ board 33
  twice : ∀ p ∈ board 33, point (point p) = p
  legal : ∀ s ∈ placements 33, s.image point ∈ placements 33

def transform (m : Reflection) (F : Family) : Family :=
  F.image (fun s => s.image m.point)

theorem point_injective (m : Reflection) {p q : Cell}
    (hp : p ∈ board 33) (hq : q ∈ board 33) (eq : m.point p = m.point q) : p = q :=
  (m.twice p hp).symm.trans ((congrArg m.point eq).trans (m.twice q hq))

theorem image_twice (m : Reflection) {H : Tile} (sub : H ⊆ board 33) :
    (H.image m.point).image m.point = H := by
  ext p
  constructor
  · intro hp
    obtain ⟨q,hq,eq⟩ := Finset.mem_image.mp hp
    obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp hq
    rw [m.twice r (sub hr)] at eq
    exact eq ▸ hr
  · intro hp
    exact Finset.mem_image.mpr ⟨m.point p,Finset.mem_image.mpr ⟨p,hp,rfl⟩,
      m.twice p (sub hp)⟩

theorem transform_packing (m : Reflection) {F : Family} (hF : IsPacking 33 F) :
    IsPacking 33 (transform m F) := by
  constructor
  · intro s hs
    obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hs
    exact m.legal t (hF.1 t ht)
  · intro s hs t ht ne
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hs
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp ht
    apply Finset.disjoint_left.mpr
    intro p hp hq
    obtain ⟨a,ha,ea⟩ := Finset.mem_image.mp hp
    obtain ⟨b,hb,eb⟩ := Finset.mem_image.mp hq
    have eq := point_injective m (legal_subset (hF.1 u hu) ha)
      (legal_subset (hF.1 v hv) hb) (ea.trans eb.symm)
    subst b
    exact Finset.disjoint_left.mp (hF.2 hu hv
      (fun same => ne (congrArg (fun z : Tile => z.image m.point) same))) ha hb

theorem covered_transform (m : Reflection) (F : Family) :
    covered (transform m F) = (covered F).image m.point := by
  ext p
  constructor
  · intro hp
    obtain ⟨s,hs,hp⟩ := Finset.mem_biUnion.mp hp
    obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hs
    obtain ⟨q,hq,eq⟩ := Finset.mem_image.mp hp
    exact Finset.mem_image.mpr ⟨q,Finset.mem_biUnion.mpr ⟨t,ht,hq⟩,eq⟩
  · intro hp
    obtain ⟨q,hq,eq⟩ := Finset.mem_image.mp hp
    obtain ⟨t,ht,hq⟩ := Finset.mem_biUnion.mp hq
    exact Finset.mem_biUnion.mpr ⟨t.image m.point,
      Finset.mem_image.mpr ⟨t,ht,rfl⟩,Finset.mem_image.mpr ⟨q,hq,eq⟩⟩

theorem covered_iff (m : Reflection) {F : Family} (hF : IsPacking 33 F)
    {p : Cell} (hp : p ∈ board 33) :
    m.point p ∈ covered (transform m F) ↔ p ∈ covered F := by
  rw [covered_transform]
  constructor
  · intro hit
    obtain ⟨q,hq,eq⟩ := Finset.mem_image.mp hit
    exact point_injective m (covered_subset hF hq) hp eq ▸ hq
  · intro hit
    exact Finset.mem_image.mpr ⟨p,hit,rfl⟩

theorem hole_iff (m : Reflection) {F : Family} (hF : IsPacking 33 F)
    {p : Cell} (hp : p ∈ board 33) :
    m.point p ∈ holes 33 (transform m F) ↔ p ∈ holes 33 F := by
  simp only [holes,Finset.mem_sdiff,m.inside p hp,hp,true_and,covered_iff m hF hp]

theorem holes_transform (m : Reflection) {F : Family} (hF : IsPacking 33 F) :
    holes 33 (transform m F) = (holes 33 F).image m.point := by
  ext p
  constructor
  · intro hp
    have bp := (Finset.mem_sdiff.mp hp).1
    have rev : m.point p ∈ holes 33 F := by
      apply (hole_iff m hF (m.inside p bp)).mp
      simpa only [m.twice p bp] using hp
    exact Finset.mem_image.mpr ⟨m.point p,rev,m.twice p bp⟩
  · intro hp
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hp
    exact (hole_iff m hF (Finset.mem_sdiff.mp hq).1).mpr hq

theorem holes_card (m : Reflection) {F : Family} (hF : IsPacking 33 F) :
    (holes 33 (transform m F)).card = (holes 33 F).card := by
  rw [holes_transform m hF]
  apply Finset.card_image_of_injOn
  intro p hp q hq eq
  exact point_injective m (Finset.mem_sdiff.mp hp).1 (Finset.mem_sdiff.mp hq).1 eq

theorem family_card (m : Reflection) {F : Family} (hF : IsPacking 33 F) :
    (transform m F).card = F.card := by
  apply Finset.card_image_of_injOn
  intro s hs t ht eq
  calc
    s = (s.image m.point).image m.point := (image_twice m (legal_subset (hF.1 s hs))).symm
    _ = (t.image m.point).image m.point := congrArg (fun z : Tile => z.image m.point) eq
    _ = t := image_twice m (legal_subset (hF.1 t ht))

def transposePoint (p : Cell) : Cell := (p.2,p.1)
def reflectRowPoint (p : Cell) : Cell := (32-p.1,p.2)

theorem transpose_shape (i j a b : Nat) (ha : a ≤ 1) (hb : b ≤ 1) :
    (vCells i j a b).image transposePoint = vCells j i b a := by
  ext p
  rcases p with ⟨r,c⟩
  constructor
  · intro hp
    obtain ⟨⟨u,v⟩,hu,eq⟩ := Finset.mem_image.mp hp
    have h := (mem_shape ha hb).mp hu
    simp only [transposePoint,Prod.mk.injEq] at eq
    apply (mem_shape hb ha).mpr
    omega
  · intro hp
    have h := (mem_shape hb ha).mp hp
    refine Finset.mem_image.mpr ⟨(c,r),(mem_shape ha hb).mpr ?_,rfl⟩
    omega

theorem reflectRow_shape (i j a b : Nat) (hi : i+3 ≤ 33)
    (ha : a ≤ 1) (hb : b ≤ 1) :
    (vCells i j a b).image reflectRowPoint = vCells (30-i) j (1-a) b := by
  have ha' : 1-a ≤ 1 := by omega
  ext p
  rcases p with ⟨r,c⟩
  constructor
  · intro hp
    obtain ⟨⟨u,v⟩,hu,eq⟩ := Finset.mem_image.mp hp
    have h := (mem_shape ha hb).mp hu
    simp only [reflectRowPoint,Prod.mk.injEq] at eq
    apply (mem_shape ha' hb).mpr
    omega
  · intro hp
    have h := (mem_shape ha' hb).mp hp
    refine Finset.mem_image.mpr ⟨(32-r,c),(mem_shape ha hb).mpr ?_,?_⟩
    · omega
    · apply Prod.ext
      · change 32-(32-r)=r
        omega
      · rfl

def transpose : Reflection where
  point := transposePoint
  inside := by
    rintro ⟨r,c⟩ hp
    have h := mem_board.mp hp
    exact mem_board.mpr ⟨h.2,h.1⟩
  twice := by rintro ⟨r,c⟩ _; rfl
  legal := by
    intro s hs
    obtain ⟨i,j,a,b,hi,hj,ha,hb,rfl⟩ := hs
    rw [transpose_shape i j a b ha hb]
    exact ⟨j,i,b,a,hj,hi,hb,ha,rfl⟩

def reflectRow : Reflection where
  point := reflectRowPoint
  inside := by
    rintro ⟨r,c⟩ hp
    have h := mem_board.mp hp
    apply mem_board.mpr
    dsimp [reflectRowPoint]
    omega
  twice := by
    rintro ⟨r,c⟩ hp
    have h := mem_board.mp hp
    apply Prod.ext
    · change 32-(32-r)=r
      omega
    · rfl
  legal := by
    intro s hs
    obtain ⟨i,j,a,b,hi,hj,ha,hb,rfl⟩ := hs
    rw [reflectRow_shape i j a b hi ha hb]
    exact ⟨30-i,j,1-a,b,by omega,hj,by omega,hb,rfl⟩

theorem filtered_holes_card (m : Reflection) {F : Family} (hF : IsPacking 33 F)
    (P : Cell → Prop) [DecidablePred P] :
    ((holes 33 (transform m F)).filter P).card =
      ((holes 33 F).filter (fun p => P (m.point p))).card := by
  have eq : (holes 33 (transform m F)).filter P =
      ((holes 33 F).filter (fun p => P (m.point p))).image m.point := by
    rw [holes_transform m hF]
    ext p
    constructor
    · intro hp
      obtain ⟨hit,yes⟩ := Finset.mem_filter.mp hp
      obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hit
      exact Finset.mem_image.mpr ⟨q,Finset.mem_filter.mpr ⟨hq,yes⟩,rfl⟩
    · intro hp
      obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hp
      obtain ⟨hit,yes⟩ := Finset.mem_filter.mp hq
      exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨q,hit,rfl⟩,yes⟩
  rw [eq]
  apply Finset.card_image_of_injOn
  intro p hp q hq same
  exact point_injective m (Finset.mem_sdiff.mp (Finset.mem_filter.mp hp).1).1
    (Finset.mem_sdiff.mp (Finset.mem_filter.mp hq).1).1 same

end Packing33Pilot.Symmetry
