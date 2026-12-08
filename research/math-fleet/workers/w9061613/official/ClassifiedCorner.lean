import CornerFrames
import PhysicalDouble
import RegisteredZones
namespace PentominoPhysicalZones
open PentominoPhysical PentominoHoleExclusions PentominoDirectDouble
open PentominoNineHoles (Zone locate)
open PentominoOrdinaryFrontier (pattern)
open OMA.S_oeis_a214294

def matches {n : Nat} (F : Finset (Finset (Nat × Nat))) (s t : Bool) (p : Nat) :=
  ∀ x<15, ∀ y<15, defect (n:=n) F (frame n s t (x,y)) ↔ pattern p x y

theorem local_zone {n x y : Nat} (hn : 30≤n) (s t : Bool) (hx : x<15) (hy : y<15) :
    locate n (frame n s t (x,y))=cornerZone s t := by
  have xb : x<n := by omega
  have yb : y<n := by omega
  have xr : ¬n-1-x<15 := by omega
  have yr : ¬n-1-y<15 := by omega
  have xe : n≤n-1-x+15 := by omega
  have ye : n≤n-1-y+15 := by omega
  cases s <;> cases t <;> simp [locate,frame,coordinate,cornerZone,hx,hy,xb,yb,xr,yr,xe,ye]

theorem index_frame {n : Nat} (hn : 30≤n) (s t : Bool) (i : Fin 81) :
    cornerPoint n s t i=frame n s t (i.val/9,i.val%9) := by
  have hi := i.isLt
  have xb : i.val/9<n := by omega
  have yb : i.val%9<n := by omega
  cases s <;> cases t <;> simp [cornerPoint,coordinate,frame,xb,yb]

theorem ordinary_to_pattern {a b : Nat} (o : ordinary a b=true) :
    ∃ p<4, ∀ x y, (((x,y)=(a/9,a%9) ∨ (x,y)=(b/9,b%9)) ↔ pattern p x y) := by
  have e : (a=0 ∧ b=2) ∨ (a=0 ∧ b=18) ∨ (a=3 ∧ b=29) ∨ (a=21 ∧ b=27) := by
    simpa [ordinary,or_assoc] using o
  rcases e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ⟨0,by decide,fun x y => by simp [pattern] <;> omega⟩
  · exact ⟨1,by decide,fun x y => by simp [pattern] <;> omega⟩
  · exact ⟨2,by decide,fun x y => by simp [pattern] <;> omega⟩
  · exact ⟨3,by decide,fun x y => by simp [pattern] <;> omega⟩

theorem classified_corner {n : Nat} (large : 30≤n) {F : Finset (Finset (Nat × Nat))}
    (pack : IsPacking n F) (s t : Bool)
    (lower : 2≤cornerCount n (BoardHoles n F) s t)
    (double : (zoneHoles n (BoardHoles n F) (cornerZone s t)).card=2) :
    ∃ p<4, matches (n:=n) F s t p := by
  classical
  let H := BoardHoles n F
  let I := (Finset.univ : Finset (Fin 81)).filter (fun i => cornerPoint n s t i∈H)
  have sub := zone_contains_registered large H s t
  have num : (actualCorner n H s t).card=cornerCount n H s t := actualCorner_card (by omega) H s t
  have same : actualCorner n H s t=zoneHoles n H (cornerZone s t) :=
    Finset.eq_of_subset_of_card_le sub (by rw [num,double]; exact lower)
  have iCard : I.card=2 := by
    change cornerCount n H s t=2
    rw [←num,same,double]
  obtain ⟨a,b,ne,ij⟩ := Finset.card_eq_two.mp iCard
  have ordered (u v : Fin 81) (uv : u.val<v.val) (pair : I={u,v}) :
      ∃ p<4, matches (n:=n) F s t p := by
    have pairs : actualCorner n H s t={cornerPoint n s t u,cornerPoint n s t v} := by
      change I.image (cornerPoint n s t)=_
      simp [pair]
    have physical (x : Nat) (hx : x<15) (y : Nat) (hy : y<15) :
        defect (n:=n) F (frame n s t (x,y)) ↔
          ((x,y)=(u.val/9,u.val%9) ∨ (x,y)=(v.val/9,v.val%9)) := by
      have hz := local_zone large s t hx hy
      change frame n s t (x,y)∈H ↔ _
      have atCorner : frame n s t (x,y)∈H ↔ frame n s t (x,y)∈zoneHoles n H (cornerZone s t) := by
        simp [zoneHoles,hz]
      rw [atCorner,←same,pairs,index_frame large s t u,index_frame large s t v]
      simp [(frame_inv n s t).injective.eq_iff]
    have certified := PentominoDoublePhysical.corner_pair_ordinary (by omega : 15≤n) u.isLt v.isLt uv
      (framed_packing s t pack) (fun x hx y hy => (framed_defect s t F (x,y)).trans (physical x hx y hy))
    obtain ⟨k,hk,shape⟩ := ordinary_to_pattern certified
    exact ⟨k,hk,fun x hx y hy => (physical x hx y hy).trans (shape x y)⟩
  have different : a.val≠b.val := fun h => ne (Fin.ext h)
  by_cases before : a.val<b.val
  · exact ordered a b before ij
  · exact ordered b a (by omega) (by simpa only [Finset.pair_comm] using ij)

end PentominoPhysicalZones
#print axioms PentominoPhysicalZones.classified_corner
