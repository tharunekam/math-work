import FleetHelpers.RootLinkCover
import FleetHelpers.FiniteRootCount

namespace FleetHelpers.OneOutsiderBound
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V]

def W (z : V) := (univ : Finset V).erase z
def inside (z : V) := (W z).powersetCard 2
def spoke (z x : V) : Finset V := {z,x}
def spokes (z : V) := (W z).image (spoke z)
def inner (z : V) (A : Finset (Finset V)) := A∩inside z
def outer (z : V) (A : Finset (Finset V)) := (W z).filter (fun x => spoke z x∈A)
def holes (z : V) (A B : Finset (Finset V)) := inside z\(inner z A∪inner z B)
def deficient (z : V) (A B : Finset (Finset V)) := W z\(outer z A∩outer z B)
def triangleFreeOn (F A : Finset (Finset V)) := ∀ T∈F,¬T.powersetCard 2⊆A
def separated (z : V) (A B : Finset (Finset V)) := Disjoint (inner z A) (inner z B)
def independence (F : Finset (Finset V)) (z : V) : Nat :=
  ((W z).powerset.filter (fun X => ∀ T∈F,z∈T → ¬T⊆insert z X)).sup Finset.card

private theorem spokeInject (z : V) : Set.InjOn (spoke z) (W z) := by
  intro x hx y hy eq
  have xz := (mem_erase.mp hx).1
  have hit : x∈spoke z y := eq ▸ (by simp [spoke] : x∈spoke z x)
  simpa [spoke,xz] using hit

private theorem split (z : V) (A : Finset (Finset V)) (u : A.IsUniform 2) :
    A.card=(inner z A).card+(outer z A).card := by
  classical
  have partition : inside z∪spokes z=(univ : Finset V).powersetCard 2 := by
    ext P
    constructor
    · intro h
      rcases mem_union.mp h with h|h
      · exact mem_powersetCard.mpr ⟨subset_univ _,(mem_powersetCard.mp h).2⟩
      · obtain ⟨x,hx,rfl⟩ := mem_image.mp h
        have xz := (mem_erase.mp hx).1
        exact mem_powersetCard.mpr ⟨subset_univ _,by simp [spoke,Ne.symm xz]⟩
    · intro h
      obtain ⟨x,y,xy,rfl⟩ := card_eq_two.mp (mem_powersetCard.mp h).2
      by_cases xz : x=z
      · subst x
        exact mem_union_right _ (mem_image.mpr ⟨y,mem_erase.mpr ⟨Ne.symm xy,mem_univ _⟩,rfl⟩)
      by_cases yz : y=z
      · subst y
        exact mem_union_right _ (mem_image.mpr ⟨x,mem_erase.mpr ⟨xy,mem_univ _⟩,by
          ext v; simp [spoke,or_comm]⟩)
      · apply mem_union_left
        exact mem_powersetCard.mpr ⟨fun v hv => mem_erase.mpr ⟨by
          rcases mem_insert.mp hv with hit|single
          · exact hit.symm ▸ xz
          · exact (mem_singleton.mp single).symm ▸ yz,mem_univ _⟩,(mem_powersetCard.mp h).2⟩
  have sep : Disjoint (inside z) (spokes z) := by
    apply disjoint_left.mpr
    intro P i j
    obtain ⟨x,_,rfl⟩ := mem_image.mp j
    have zmem := (mem_powersetCard.mp i).1 (by simp [spoke] : z∈spoke z x)
    exact (mem_erase.mp zmem).1 rfl
  have all : A∩(inside z∪spokes z)=A := by
    rw [partition]
    exact inter_eq_left.mpr (fun T ht => mem_powersetCard.mpr ⟨subset_univ _,u T ht⟩)
  have count := congrArg Finset.card all
  rw [FiniteRootCount.hitUnion _ _ _ sep] at count
  have eq : (outer z A).card=(A∩spokes z).card := FiniteRootCount.counted _ _ _ (spokeInject z)
  rw [eq]
  exact count.symm

private theorem cost (z : V) (A B : Finset (Finset V)) (uA : A.IsUniform 2) (uB : B.IsUniform 2)
    (sep : separated z A B) :
    A.card+B.card+(holes z A B).card+(deficient z A B).card≤
      (W z).card.choose 2+2*(W z).card := by
  have i : inner z A∪inner z B⊆inside z := union_subset inter_subset_right inter_subset_right
  have inclA : outer z A⊆W z := filter_subset _ _
  have inclB : outer z B⊆W z := filter_subset _ _
  have incl : outer z A∩outer z B⊆W z := inter_subset_left.trans inclA
  have innerSize : (inside z).card=(W z).card.choose 2 := card_powersetCard _ _
  have iCard := card_le_card i
  rw [card_union_of_disjoint sep,innerSize] at iCard
  have g := card_union_add_card_inter (outer z A) (outer z B)
  have cap := card_le_card (union_subset inclA inclB)
  have hBound := card_le_card incl
  have missing := card_sdiff_of_subset i
  rw [card_union_of_disjoint sep,innerSize] at missing
  have deficientSize := card_sdiff_of_subset incl
  rw [split z A uA,split z B uB]
  unfold holes deficient
  omega

omit [Fintype V] in
private theorem reversePair (x y : V) : ({x,y} : Finset V)={y,x} := by
  ext i
  simp [or_comm]

private theorem covered (F A B : Finset (Finset V)) (z : V) (u : F.IsUniform 3)
    (ca : triangleFreeOn F A) (cb : triangleFreeOn F B) :
    ∀ T∈F,z∈T → T.erase z∈holes z A B ∨ ∃ x∈T,x∈deficient z A B := by
  classical
  intro T ht hz
  have pSize : (T.erase z).card=2 := by rw [card_erase_of_mem hz,u T ht]
  obtain ⟨x,y,xy,pEq⟩ := card_eq_two.mp pSize
  have t : T={z,x,y} := by rw [←pEq,insert_erase hz]
  have X := mem_erase.mp (pEq.symm ▸ (by simp : x∈({x,y} : Finset V)))
  have Y := mem_erase.mp (pEq.symm ▸ (by simp : y∈({x,y} : Finset V)))
  have xW : x∈W z := mem_erase.mpr ⟨X.1,mem_univ _⟩
  have yW : y∈W z := mem_erase.mpr ⟨Y.1,mem_univ _⟩
  by_cases dx : x∈deficient z A B
  · exact Or.inr ⟨x,X.2,dx⟩
  by_cases dy : y∈deficient z A B
  · exact Or.inr ⟨y,Y.2,dy⟩
  have dup (v : V) (hv : v∈W z) (off : v∉deficient z A B) : spoke z v∈A ∧ spoke z v∈B := by
    have both : v∈outer z A∩outer z B := by
      by_contra no
      exact off (mem_sdiff.mpr ⟨hv,no⟩)
    exact ⟨(mem_filter.mp (mem_inter.mp both).1).2,(mem_filter.mp (mem_inter.mp both).2).2⟩
  have lx := dup x xW dx
  have ly := dup y yW dy
  have check (C : Finset (Finset V)) (hc : triangleFreeOn F C) (zx : spoke z x∈C)
      (zy : spoke z y∈C) : {x,y}∉C := by
    intro hit
    apply hc T ht
    intro Q hQ
    obtain ⟨i,j,ij,rfl⟩ := card_eq_two.mp (mem_powersetCard.mp hQ).2
    have qi := (mem_powersetCard.mp hQ).1 (by simp : i∈({i,j} : Finset V))
    have qj := (mem_powersetCard.mp hQ).1 (by simp : j∈({i,j} : Finset V))
    rw [t] at qi qj
    simp only [mem_insert,mem_singleton] at qi qj
    rcases qi with rfl|rfl|rfl <;> rcases qj with rfl|rfl|rfl <;>
      first | exact (ij rfl).elim | exact zx | exact zy | exact hit |
        simpa only [spoke,reversePair] using zx | simpa only [spoke,reversePair] using zy |
        simpa only [reversePair] using hit
  apply Or.inl
  apply mem_sdiff.mpr
  refine ⟨mem_powersetCard.mpr ⟨fun v hv => mem_erase.mpr ⟨(mem_erase.mp hv).1,mem_univ _⟩,pSize⟩,?_⟩
  rw [pEq]
  intro both
  rcases mem_union.mp both with left|right
  · exact check A ca lx.1 ly.1 (mem_inter.mp left).1
  · exact check B cb lx.2 ly.2 (mem_inter.mp right).1

theorem cover (F A B : Finset (Finset V)) (z : V) (u : F.IsUniform 3)
    (ca : triangleFreeOn F A) (cb : triangleFreeOn F B) :
    ∃ D⊆W z,D.card≤(holes z A B).card+(deficient z A B).card ∧
      ∀ T∈F,z∈T → ∃ x∈T,x∈D := by
  classical
  let H := holes z A B
  have nonempty (p : {T // T∈H}) : p.val.Nonempty := by
    apply Finset.card_pos.mp
    rw [(mem_powersetCard.mp (mem_sdiff.mp p.property).1).2]
    decide
  let adopt := fun p : {T // T∈H} => (nonempty p).choose
  have selected (p : {T // T∈H}) : adopt p∈p.val := (nonempty p).choose_spec
  let chosen := H.attach.image adopt
  let D := chosen∪deficient z A B
  have chosenIn : chosen⊆W z := by
    rintro x hx
    obtain ⟨p,_,rfl⟩ := mem_image.mp hx
    exact (mem_powersetCard.mp (mem_sdiff.mp p.property).1).1 (selected p)
  have ds : D⊆W z := union_subset chosenIn sdiff_subset
  have h : chosen.card≤H.card := by
    have q := (Finset.card_image_le : (H.attach.image adopt).card≤H.attach.card)
    simpa using q
  have cost := card_union_le chosen (deficient z A B)
  refine ⟨D,ds,?_,?_⟩
  · change (chosen∪deficient z A B).card≤H.card+(deficient z A B).card
    omega
  · intro T ht hz
    rcases covered F A B z u ca cb T ht hz with hole|direct
    · let p : {P // P∈H} := ⟨T.erase z,hole⟩
      exact ⟨adopt p,(mem_erase.mp (selected p)).2,mem_union_left _ (mem_image.mpr ⟨p,mem_attach _ _,rfl⟩)⟩
    · obtain ⟨x,hx,hd⟩ := direct
      exact ⟨x,hx,mem_union_right _ hd⟩

/-- With exactly one outsider, a pair in W costs one root-link slot if omitted at
both roots, and a spoke costs one slot for missing at least one root. The old
ordinary link at the outsider therefore has an independent set of size at least
the number of star neighbours less this loss. -/
theorem estimate (F A B : Finset (Finset V)) (z : V) (u : F.IsUniform 3)
    (uA : A.IsUniform 2) (uB : B.IsUniform 2) (noBoth : separated z A B)
    (ca : triangleFreeOn F A) (cb : triangleFreeOn F B) :
    (W z).card+A.card+B.card+F.card≤
      (W z).card.choose 2+2*(W z).card+F.card+independence F z := by
  classical
  obtain ⟨D,sub,paid,meets⟩ := cover F A B z u ca cb
  let X := W z\D
  have valid : ∀ T∈F,z∈T → ¬T⊆insert z X := by
    intro T ht hz inc
    obtain ⟨x,hx,hd⟩ := meets T ht hz
    rcases mem_insert.mp (inc hx) with xz|xp
    · exact (mem_erase.mp (sub hd)).1 xz
    · exact (mem_sdiff.mp xp).2 hd
  have lower : X.card ≤ independence F z := by
    unfold independence
    apply Finset.le_sup (f := Finset.card)
    simp only [Finset.mem_filter, Finset.mem_powerset]
    exact ⟨sdiff_subset, valid⟩
  have xs : X.card=(W z).card-D.card := card_sdiff_of_subset sub
  have inSize := card_le_card sub
  have bound := cost z A B uA uB noBoth
  omega

end FleetHelpers.OneOutsiderBound
