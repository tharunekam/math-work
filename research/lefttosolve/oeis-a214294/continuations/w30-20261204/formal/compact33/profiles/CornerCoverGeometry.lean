import BitTransfer
import PhysicalProjection

set_option maxHeartbeats 150000


namespace CapDP.CornerCover
open OMA.S_oeis_a214294 Packing33Pilot CapDP.BitTransfer

abbrev Id := Fin 1156
abbrev Tiles := Finset Id

def tile (t : Id) : Tile := vCells (t.val/68) ((t.val/4)%17) ((t.val/2)%2) (t.val%2)
def cover (T : Tiles) : Tile := T.biUnion tile
def family (T : Tiles) : Family := T.image tile

def key (p : Cell) : Nat := 32*p.1+p.2
def decodePoint (v : Nat) : Cell := (v/32,v%32)
def codes (W : Tile) : Finset Nat := W.image key
def core : Finset Nat := codes (board 17)
def point (i : Fin 289) : Cell := (i.val/17,i.val%17)

theorem point_core (i : Fin 289) : point i∈board 17 := by
  apply mem_board.mpr
  constructor <;> dsimp [point] <;> omega

theorem decode_key (p : Cell) (small : p.2<32) : decodePoint (key p)=p := by
  rcases p with ⟨r,c⟩
  apply Prod.ext <;> dsimp [decodePoint,key] at * <;> omega

theorem tile_bound (t : Id) {p : Cell} (mem : p∈tile t) : p.1<19 ∧ p.2<19 := by
  rcases p with ⟨r,c⟩
  have h := (mem_shape (i:=t.val/68) (j:=(t.val/4)%17) (a:=(t.val/2)%2) (b:=t.val%2)
    (by omega) (by omega)).mp mem
  dsimp
  omega

def eastPoint (i : Nat) : Cell := (i/2,17+i%2)
def southPoint (i : Nat) : Cell := (17+i%2,i/2)
def port (pointAt : Nat → Cell) (t : Id) : Finset Nat :=
  (Finset.range 32).filter (fun i => pointAt i∈tile t)

def shareIndex (t : Id) : Nat :=
  4*(3*(t.val/68-14)+((t.val/4)%17-14))+2*((t.val/2)%2)+t.val%2

def touchesSE (t : Id) : Prop := ∃ p∈tile t, 16≤p.1 ∧ 16≤p.2
instance (t : Id) : Decidable (touchesSE t) := by unfold touchesSE; infer_instance

def share (t : Id) : Finset Nat := if touchesSE t then {shareIndex t} else ∅
def east (T : Tiles) : Nat := encode (T.biUnion (port eastPoint))
def south (T : Tiles) : Nat := encode (T.biUnion (port southPoint))
def shared (T : Tiles) : Nat := encode (T.biUnion share)

theorem east_bit (T : Tiles) (i : Nat) : (east T).testBit i=true ↔ i<32 ∧ eastPoint i∈cover T := by
  simp only [east,bit_encode,Finset.mem_biUnion,port,Finset.mem_filter,Finset.mem_range,cover]
  aesop

theorem south_bit (T : Tiles) (i : Nat) : (south T).testBit i=true ↔ i<32 ∧ southPoint i∈cover T := by
  simp only [south,bit_encode,Finset.mem_biUnion,port,Finset.mem_filter,Finset.mem_range,cover]
  aesop

theorem shared_bit (T : Tiles) (i : Nat) :
    (shared T).testBit i=true ↔ ∃ t∈T, touchesSE t ∧ shareIndex t=i := by
  rw [shared,bit_encode,Finset.mem_biUnion]
  constructor
  · rintro ⟨t,ht,h⟩
    by_cases yes : touchesSE t
    · exact ⟨t,ht,yes,(by simpa [share,yes] using h : i=shareIndex t).symm⟩
    · simp [share,yes] at h
  · rintro ⟨t,ht,yes,rfl⟩
    exact ⟨t,ht,by simp [share,yes]⟩

structure State where
  occ : Nat
  e : Nat
  s : Nat
  j : Nat
  deriving DecidableEq, Inhabited

def state (H : Tile) (P : Tiles) : State :=
  ⟨encode (codes H ∪ P.biUnion (fun t => codes (tile t))),east P,south P,shared P⟩

def tag (t : Id) : State :=
  ⟨encode (codes (tile t)),encode (port eastPoint t),encode (port southPoint t),encode (share t)⟩

def add (s x : State) : State := ⟨s.occ ||| x.occ,s.e ||| x.e,s.s ||| x.s,s.j ||| x.j⟩

theorem state_insert (H : Tile) (P : Tiles) (t : Id) :
    state H (insert t P)=add (state H P) (tag t) := by
  have occ : codes H ∪ (insert t P).biUnion (fun u => codes (tile u)) =
      (codes H ∪ P.biUnion (fun u => codes (tile u))) ∪ codes (tile t) := by
    ext x
    simp only [Finset.mem_union,Finset.mem_biUnion,Finset.mem_insert]
    aesop
  have proj (f : Id → Finset Nat) :
      (insert t P).biUnion f=P.biUnion f ∪ f t := by
    ext i
    simp only [Finset.mem_biUnion,Finset.mem_insert,Finset.mem_union]
    aesop
  simp only [state,east,south,shared,occ,proj,encode_or,add,tag]

def TouchesCore (T : Tiles) : Prop := ∀ t∈T, ∃ p∈tile t, p∈board 17
def Separate (T : Tiles) : Prop := ∀ t∈T, ∀ u∈T, t≠u → Disjoint (tile t) (tile u)

theorem real_occ {T P : Tiles} (_inc : P ⊆ T) (p : Cell) (hc : p.2<32) :
    (state (board 17 \ cover T) P).occ.testBit (key p)=true ↔
    p∈board 17 \ cover T ∨ p∈cover P := by
  rw [state,bit_encode,Finset.mem_union]
  constructor
  · rintro (hh|hp)
    · obtain ⟨q,hq,eq⟩ := Finset.mem_image.mp hh
      have bound := (mem_board.mp (Finset.mem_sdiff.mp hq).1).2
      have same : q=p := by
        rw [←decode_key p hc,←eq,decode_key q (by omega)]
      exact Or.inl (same ▸ hq)
    · obtain ⟨u,hu,hit⟩ := Finset.mem_biUnion.mp hp
      obtain ⟨q,hq,eq⟩ := Finset.mem_image.mp hit
      have bound := (tile_bound u hq).2
      have same : q=p := by
        rw [←decode_key p hc,←eq,decode_key q (by omega)]
      exact Or.inr (Finset.mem_biUnion.mpr ⟨u,hu,same ▸ hq⟩)
  · rintro (hh|hp)
    · exact Or.inl (Finset.mem_image.mpr ⟨_,hh,rfl⟩)
    · obtain ⟨u,hu,hit⟩ := Finset.mem_biUnion.mp hp
      exact Or.inr (Finset.mem_biUnion.mpr ⟨u,hu,Finset.mem_image.mpr ⟨_,hit,rfl⟩⟩)

theorem can_add {T P : Tiles} (inc : P ⊆ T) (disjoint : Separate T) {t : Id}
    (yes : t∈T) (fresh : t∉P) :
    ((state (board 17 \ cover T) P).occ &&& (tag t).occ)=0 := by
  apply (disjoint_iff_zero ..).mp
  apply Finset.disjoint_left.mpr
  intro x prior hit
  obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hit
  have inside := (tile_bound t hp).2
  have mark := (bit_encode _ _).mpr prior
  have belongs : p∈cover T := Finset.mem_biUnion.mpr ⟨t,yes,hp⟩
  rcases (real_occ inc p (by omega)).mp mark with h | h
  · exact (Finset.mem_sdiff.mp h).2 belongs
  · obtain ⟨u,hu,hit⟩ := Finset.mem_biUnion.mp h
    have ne : t≠u := by rintro rfl; exact fresh hu
    exact Finset.disjoint_left.mp (disjoint t yes u (inc hu) ne) hp hit

end CapDP.CornerCover
