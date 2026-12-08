import PhysicalTriple
import ClassifiedCorner
namespace PentominoPhysicalZones
open OMA.S_oeis_a214294 PentominoHoleExclusions PentominoPhysical
open PentominoNineHoles (locate)
open PentominoTripleTable (coord index coord_index index_lt)
open PentominoDoublePhysical (code_inverse)

theorem local_zone_iff {n x y : Nat} (large : 30≤n) (s t : Bool) (hx : x<n) (hy : y<n) :
    locate n (frame n s t (x,y))=cornerZone s t ↔ x<15 ∧ y<15 := by
  cases s <;> cases t <;> simp [locate,coordinate,frame,cornerZone,hx,hy] <;>
    split_ifs <;> simp_all <;> omega

theorem sorted_three {X : Finset Nat} (size : X.card=3) :
    ∃ a b c : Nat, a<b ∧ b<c ∧ X={a,b,c} := by
  obtain ⟨x,y,z,xy,xz,yz,h⟩ := Finset.card_eq_three.mp size
  have cases' : (x<y ∧ y<z) ∨ (x<z ∧ z<y) ∨ (y<x ∧ x<z) ∨
      (y<z ∧ z<x) ∨ (z<x ∧ x<y) ∨ (z<y ∧ y<x) := by omega
  rcases cases' with h₁|h₁|h₁|h₁|h₁|h₁
  · exact ⟨x,y,z,h₁.1,h₁.2,h⟩
  · exact ⟨x,z,y,h₁.1,h₁.2,by rw [h]; ext; simp [or_comm,or_left_comm]⟩
  · exact ⟨y,x,z,h₁.1,h₁.2,by rw [h]; ext; simp [or_comm,or_left_comm]⟩
  · exact ⟨y,z,x,h₁.1,h₁.2,by rw [h]; ext; simp [or_comm,or_left_comm]⟩
  · exact ⟨z,x,y,h₁.1,h₁.2,by rw [h]; ext; simp [or_comm,or_left_comm]⟩
  · exact ⟨z,y,x,h₁.1,h₁.2,by rw [h]; ext; simp [or_comm,or_left_comm]⟩

/-- The 9-square is numbered first, so sorting the three physical holes places
both required 9-square holes first even when the third lies in the outer annulus. -/
theorem classified_triple {n : Nat} (large : 30≤n) {F : Finset (Finset (Nat × Nat))}
    (pack : IsPacking n F) (s t : Bool)
    (lower : 2≤cornerCount n (BoardHoles n F) s t)
    (three : (zoneHoles n (BoardHoles n F) (cornerZone s t)).card=3) :
    ∃ a b k : Nat, a<b ∧ b<k ∧ b<81 ∧ k<225 ∧ PentominoTripleTable.listed a b k=true ∧
      ∀ x<15, ∀ y<15, defect (n:=n) F (frame n s t (x,y)) ↔
        (x,y)=coord a ∨ (x,y)=coord b ∨ (x,y)=coord k := by
  classical
  let H := BoardHoles n F
  let f := fun i => frame n s t (coord i)
  let X := (Finset.range 225).filter (fun i => f i∈H)
  let C := zoneHoles n H (cornerZone s t)
  have inj : Set.InjOn f (X : Set Nat) := by
    intro i hi j hj eq
    have si := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
    have sj := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
    have same := (frame_inv n s t).injective eq
    have ci := code_inverse si
    have cj := code_inverse sj
    simpa only [same,cj] using ci.symm
  have all : X.image f=C := by
    ext p
    constructor
    · intro h
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp h
      obtain ⟨bound,inside⟩ := Finset.mem_filter.mp hi
      have b := PentominoTripleTable.all_positions ⟨i,Finset.mem_range.mp bound⟩
      exact Finset.mem_filter.mpr ⟨inside,local_zone large s t b.1 b.2⟩
    · intro h
      obtain ⟨hole,z⟩ := Finset.mem_filter.mp h
      obtain ⟨x,y⟩ := p
      have board := (Finset.mem_sdiff.mp hole).1
      obtain ⟨xb,yb⟩ := Finset.mem_product.mp board
      let u := coordinate n s x
      let v := coordinate n t y
      have ub : u<n := (coord_board n s x).mpr (Finset.mem_range.mp xb)
      have vb : v<n := (coord_board n t y).mpr (Finset.mem_range.mp yb)
      have eq : frame n s t (u,v)=(x,y) := by simp [u,v,frame,coord_inv]
      have inZone : u<15 ∧ v<15 := (local_zone_iff large s t ub vb).mp (by simpa only [eq] using z)
      let i := index u v
      have mapped : f i=(x,y) := by
        change frame n s t (coord (index u v))=_
        rw [coord_index inZone.1 inZone.2,eq]
      exact Finset.mem_image.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (index_lt inZone.1 inZone.2),
        by simpa only [mapped] using hole⟩,mapped⟩
  have card : X.card=3 := by rw [←Finset.card_image_of_injOn inj,all]; exact three
  let I := (Finset.univ : Finset (Fin 81)).filter (fun i=>cornerPoint n s t i∈H)
  have small : I.image Fin.val ⊆ X.filter (fun i=>i<81) := by
    intro k hk
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hk
    have bound := i.isLt
    have h := (Finset.mem_filter.mp hi).2
    have mapped : f i.val=cornerPoint n s t i := by
      rw [index_frame large]
      simp [f,coord,bound]
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
      by simpa only [mapped] using h⟩,bound⟩
  have enough : 2≤(X.filter (fun i=>i<81)).card := by
    have le := Finset.card_le_card small
    rw [Finset.card_image_of_injective I Fin.val_injective] at le
    exact Nat.le_trans lower le
  obtain ⟨a,b,k,ab,bk,allX⟩ := sorted_three card
  have bv : b<81 := by
    by_contra! high
    have sub : X.filter (fun i=>i<81) ⊆ {a} := by
      intro i hi
      obtain ⟨mem,bound⟩ := Finset.mem_filter.mp hi
      rw [allX] at mem
      simp only [Finset.mem_insert,Finset.mem_singleton] at mem ⊢
      omega
    have le := Finset.card_le_card sub
    simp at le
    omega
  have kv : k<225 := by
    have mem : k∈X := by simp [allX]
    exact Finset.mem_range.mp (Finset.mem_filter.mp mem).1
  have physical (x : Nat) (hx : x<15) (y : Nat) (hy : y<15) :
      defect (n:=n) F (frame n s t (x,y)) ↔ (x,y)=coord a ∨ (x,y)=coord b ∨ (x,y)=coord k := by
    have mapped := coord_index hx hy
    have member : defect (n:=n) F (frame n s t (x,y)) ↔ index x y ∈ X := by
      change frame n s t (x,y)∈H ↔ index x y∈X
      simp [X,f,mapped,index_lt hx hy]
    rw [member,allX]
    simp only [Finset.mem_insert,Finset.mem_singleton]
    have one (i : Nat) (v : i<225) : index x y=i ↔ (x,y)=coord i := by
      constructor
      · intro h; simpa only [h] using mapped.symm
      · intro h
        have a' := congrArg (fun p : Nat × Nat => index p.1 p.2) h
        simpa only [code_inverse v] using a'
    rw [one a (by omega),one b (by omega),one k kv]
  have inList := PentominoDoublePhysical.triple_in_catalogue (by omega : 15≤n)
    (by omega : a<81) bv kv ab bk (framed_packing s t pack)
    (fun x hx y hy => (framed_defect s t F (x,y)).trans (physical x hx y hy))
  exact ⟨a,b,k,ab,bk,bv,kv,inList,physical⟩

end PentominoPhysicalZones
#print axioms PentominoPhysicalZones.classified_triple
