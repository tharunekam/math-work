module
prelude
public import DenseWindowMultiplicity
public import RadiusGameIntervalRounding

@[expose] public section
namespace Erdos41.DenseCentreGame
open HeavyIntervalNet
open scoped BigOperators

def window (y : Int) (h : Nat) : Interval := (y-(h:Int),y+h)
def selected (row : Finset Nat) (I : Interval) : Finset Nat :=
  row.filter (fun x => Inside I (x:Int))

/-- Every finite collection of truly dense integer centres is covered by
few intervals. Every point in each covering interval serves the original
threshold after tripling the radius. Centres may be negative. -/
theorem one (A : Set Nat) (B : UnfoldedMixedShellCharge.Condition A)
    (row : Finset Nat) (sub : ∀ x∈row,x∈A) (Y : Finset Int) (h m : Nat)
    (rich : ∀ y∈Y,m≤(selected row (window y h)).card) :
    ∃ C : Finset Interval,(m-1)*(C.card*m.choose 2)≤2*(2*h+2*h+1) ∧
      (∀ I∈C,I.1≤I.2) ∧ (∀ y∈Y,∃ I∈C,Inside I y) ∧
      ∀ I∈C,∀ t,Inside I t → m≤(selected row (window t (3*h))).card := by
  classical
  let bounds (y : Int) := window y h
  let R := Y.image bounds
  have valid (I : Interval) (hi : I∈R) : I.1≤I.2 := by
    obtain ⟨y,_,rfl⟩ := Finset.mem_image.mp hi
    change y-(h:Int)≤y+h
    omega
  obtain ⟨W,sw,apart,hit⟩ := HeavyIntervalNet.greedy R valid
  have frame {I : Interval} (hi : I∈W) : ∃ y∈Y,bounds y=I := Finset.mem_image.mp (sw hi)
  let thick (I : Interval) : Interval := (I.2-(h:Int),I.2+h)
  have qrich (I : Interval) (hi : I∈W) : m≤(selected row I).card := by
    obtain ⟨y,hy,rfl⟩ := frame hi
    exact rich y hy
  have base := DenseWindowMultiplicity.blocks A B W (selected row) (fun I => I.1.toNat) (2*h) m
    (by
      intro I hI x hx
      obtain ⟨y,_,rfl⟩ := frame hI
      obtain ⟨xr,left,right⟩ := Finset.mem_filter.mp hx
      change y-(h:Int)≤x at left
      change (x:Int)≤y+h at right
      change x∈A ∧ (y-(h:Int)).toNat≤x ∧ x≤(y-(h:Int)).toNat+2*h
      exact ⟨sub x xr,by omega,by omega⟩) (by
      intro I hi J hj x hx hy
      by_contra ne
      exact apart I hi J hj ne (x:Int) (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2) qrich
  let C := W.image thick
  have card : C.card≤W.card := Finset.card_image_le
  refine ⟨C,(Nat.mul_le_mul_left (m-1) (Nat.mul_le_mul_right (m.choose 2) card)).trans base,
    ?_,?_,?_⟩
  · intro I hi
    obtain ⟨J,_,rfl⟩ := Finset.mem_image.mp hi
    change J.2-(h:Int)≤J.2+h
    omega
  · intro y hy
    obtain ⟨J,hj,left,right⟩ := hit (bounds y) (Finset.mem_image_of_mem bounds hy)
    refine ⟨thick J,Finset.mem_image_of_mem thick hj,?_⟩
    change y-(h:Int)≤J.2 at left
    change J.2≤y+h at right
    change J.2-(h:Int)≤y ∧ y≤J.2+h
    omega
  · intro I hI t ht
    obtain ⟨J,hj,rfl⟩ := Finset.mem_image.mp hI
    apply (qrich J hj).trans
    apply Finset.card_le_card
    obtain ⟨y,_,rfl⟩ := frame hj
    obtain ⟨tl,tu⟩ := ht
    change y+h-(h:Int)≤t at tl
    change t≤y+h+h at tu
    intro x hx
    obtain ⟨hm,lo,hi⟩ := Finset.mem_filter.mp hx
    change y-(h:Int)≤x at lo
    change (x:Int)≤y+h at hi
    refine Finset.mem_filter.mpr ⟨hm,?_⟩
    change t-((3*h:Nat):Int)≤x ∧ (x:Int)≤t+((3*h:Nat):Int)
    omega

/-- A real dual probability certificate for an ordinary B₃ parent's true
dense centres gives a single finite transversal at radius factor three. -/
theorem round {J : Type*} (A : Set Nat) (B : UnfoldedMixedShellCharge.Condition A)
    (row : Finset Nat) (sub : ∀x∈row,x∈A)
    (K : Finset J) (Y : J → Finset Int) (h m : J → Nat)
    (rich : ∀j∈K,∀y∈Y j,m j≤(selected row (window y (h j))).card)
    (d : Nat) (dpos : 0<d) (cap : ∀j∈K,
      2*(2*h j+2*h j+1)<(m j-1)*((d+1)*(m j).choose 2))
    (atoms : Finset Int) (w : Int → ℝ) (positive : ∀x∈atoms,0≤w x)
    (prob : (∑x ∈ atoms,w x)=1) (g : ℝ) (gpos : 0<g)
    (pay : ∀j∈K,g≤∑ x ∈ atoms,if x∈Y j then w x else 0) :
    ∃ T : Finset Int,(T.card:ℝ)*g≤(d:ℝ) ∧
      ∀ j∈K,∃ t∈T,m j≤(selected row (window t (3*h j))).card := by
  classical
  have build (j : J) (hj : j∈K) := one A B row sub (Y j) (h j) (m j) (rich j hj)
  let C (j : J) := if hj : j∈K then (build j hj).choose else ∅
  have spec (j : J) (hj : j∈K) := (build j hj).choose_spec
  have budget (j : J) (hj : j∈K) : (C j).card≤d := by
    rw [show C j=(build j hj).choose from dif_pos hj]
    by_contra absent
    have lt : d<(build j hj).choose.card := Nat.lt_of_not_ge absent
    have bad := Nat.mul_le_mul_left (m j-1)
      (Nat.mul_le_mul_right ((m j).choose 2) (show d+1≤(build j hj).choose.card by omega))
    exact (not_le_of_gt (cap j hj)) (bad.trans (spec j hj).1)
  obtain ⟨T,size,hit⟩ := RadiusGameIntervalRounding.dual K Y C atoms w positive prob d dpos g gpos
    (fun j hj => by simpa only [C,dif_pos hj] using (spec j hj).2.1) budget
    (fun j hj => by simpa only [C,dif_pos hj] using (spec j hj).2.2.1) pay
  refine ⟨T,size,?_⟩
  intro j hj
  obtain ⟨t,ht,I,hI,covered⟩ := hit j hj
  have belongs : I∈(build j hj).choose := by simpa only [C,dif_pos hj] using hI
  exact ⟨t,ht,(spec j hj).2.2.2 I belongs t covered⟩

end Erdos41.DenseCentreGame
#print axioms Erdos41.DenseCentreGame.one
#print axioms Erdos41.DenseCentreGame.round
