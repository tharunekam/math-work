import SignedColorCapacity

open Finset
open scoped Classical BigOperators
namespace Erdos132.SignedTripleCapacity
open SignedValuationLevel SignedColorCapacity
variable {I D P k : Type*} [AddCommGroup k]

def related (parent : I→P) (digit : I→k) (δ : k) (x y : I) : Prop :=
  parent y=parent x ∧ (digit y-digit x=δ ∨ digit y-digit x= -δ)

theorem related_symm {parent : I→P} {digit : I→k} {δ : k} {x y : I}
    (h : related parent digit δ x y) : related parent digit δ y x := by
  refine ⟨h.1.symm,?_⟩
  rcases h.2 with pos|neg
  · right; rw [←pos]; abel
  · left
    calc
      digit x-digit y = -(digit y-digit x) := by abel
      _ = δ := by rw [neg,neg_neg]

noncomputable def label (parent : I→P) (digit : I→k) (δ : k) (x y : I) : Bool :=
  decide (related parent digit δ x y)

noncomputable def edges (S : Finset I) (parent : I→P) (digit : I→k) (δ : k) : Finset (I×I) :=
  ordered S (label parent digit δ) true

theorem mem_edges (S : Finset I) (parent : I→P) (digit : I→k) (δ : k) (x y : I) :
    (x,y)∈edges S parent digit δ ↔ (x∈S ∧ y∈S ∧ x≠y) ∧ related parent digit δ x y := by
  classical
  simp only [edges,ordered,mem_filter,mem_offDiag,label,decide_eq_true_eq]

/-- Inserting one site introduces at most two orientations of every old
neighbor in its signed bank. No hypothesis on the other child sizes. -/
theorem insert_bound (T : Finset I) (parent : I→P) (digit : I→k) (δ : k) (a : I) :
    (edges (insert a T) parent digit δ).card ≤
      (edges T parent digit δ).card+2*(bank T parent digit δ a).card := by
  classical
  let N := bank T parent digit δ a
  let left := N.image (fun y => (a,y))
  let right := N.image (fun y => (y,a))
  have sub : edges (insert a T) parent digit δ ⊆ (edges T parent digit δ ∪left) ∪right := by
    rintro ⟨x,y⟩ edge
    obtain ⟨⟨mx,my,ne⟩,couple⟩ := (mem_edges _ _ _ _ _ _).mp edge
    rcases mem_insert.mp mx with rfl|mx
    · have old : y∈T := (mem_insert.mp my).resolve_left ne.symm
      apply mem_union_left
      apply mem_union_right
      exact mem_image.mpr ⟨y,mem_filter.mpr ⟨old,couple⟩,rfl⟩
    · rcases mem_insert.mp my with rfl|my
      · apply mem_union_right
        exact mem_image.mpr ⟨x,mem_filter.mpr ⟨mx,related_symm couple⟩,rfl⟩
      · apply mem_union_left
        apply mem_union_left
        exact (mem_edges _ _ _ _ _ _).mpr ⟨⟨mx,my,ne⟩,couple⟩
  have a₁ := card_le_card sub
  have a₂ := card_union_le (edges T parent digit δ ∪left) right
  have a₃ := card_union_le (edges T parent digit δ) left
  have a₄ : left.card ≤ N.card := card_image_le
  have a₅ : right.card ≤ N.card := card_image_le
  change (edges (insert a T) parent digit δ).card ≤ (edges T parent digit δ).card+2*N.card
  omega

/-- When the exceptional child has exactly three sites, remove two of
them. All remaining children are singletons. Each deleted site sees at
most two original representatives and the deleted pair sees no edge.
The resulting sharp budget is n+2 unordered pairs. -/
theorem triple_bound (T : Finset I) (parent : I→P) (digit : I→k) (δ : k)
    (nz : δ≠0) (u v : I) (hu : u∉T) (hv : v∉insert u T)
    (same : digit u=digit v) (cap : ∀ p a,(child T parent digit p a).card≤1) :
    (edges (insert v (insert u T)) parent digit δ).card≤2*((insert v (insert u T)).card+2) := by
  classical
  have all := bank_capacity T {true} (label parent digit δ) parent digit δ 1 cap
    (fun x _ y _ _ h => by
      have yes := mem_singleton.mp h
      exact of_decide_eq_true yes)
  simp only [sum_singleton,one_mul] at all
  change (edges T parent digit δ).card≤2*T.card at all
  have old : bank (insert u T) parent digit δ v=bank T parent digit δ v := by
    ext y
    by_cases eq : y=u
    · subst y
      simp [bank,same,nz,Ne.symm nz]
    · simp [bank,eq]
  have a := signed_neighbors T parent digit δ u 1 cap
  have b := signed_neighbors T parent digit δ v 1 cap
  have c := insert_bound T parent digit δ u
  have d := insert_bound (insert u T) parent digit δ v
  rw [old] at d
  rw [card_insert_of_notMem hv,card_insert_of_notMem hu]
  omega

/-- Distinct physical labels partition their ordered pairs even if the
bank contains additional, unselected labels. -/
theorem family_bound (S : Finset I) (C : Finset D) (color : I→I→D)
    (parent : I→P) (digit : I→k) (δ : k)
    (cover : ∀x∈S,∀y∈S,y≠x→color x y∈C→related parent digit δ x y) :
    (∑d∈C,(ordered S color d).card)≤(edges S parent digit δ).card := by
  classical
  let E := S.offDiag.filter (fun p => color p.1 p.2∈C)
  let f : I×I→D := fun p => color p.1 p.2
  have has : ∀p∈E,f p∈C := fun p hp => (mem_filter.mp hp).2
  have part := card_eq_sum_card_fiberwise (f:=f) has
  have fibers (d : D) (hd : d∈C) : E.filter (fun p => f p=d)=ordered S color d := by
    ext p
    simp only [E,f,ordered,mem_filter]
    constructor
    · exact fun h => ⟨h.1.1,h.2⟩
    · exact fun h => ⟨⟨h.1,h.2.symm ▸ hd⟩,h.2⟩
  have sub : E⊆edges S parent digit δ := by
    rintro ⟨x,y⟩ h
    obtain ⟨off,hue⟩ := mem_filter.mp h
    obtain ⟨hx,hy,ne⟩ := mem_offDiag.mp off
    exact (mem_edges _ _ _ _ _ _).mpr ⟨⟨hx,hy,ne⟩,cover x hx y hy ne.symm hue⟩
  calc
    _ = E.card := by rw [part]; exact sum_congr rfl (fun d hd => congrArg card (fibers d hd).symm)
    _ ≤ _ := card_le_card sub

theorem triple_monochrome (T : Finset I) (parent : I→P) (digit : I→k) (δ : k)
    (nz : δ≠0) (u v : I) (hu : u∉T) (hv : v∉insert u T)
    (same : digit u=digit v) (cap : ∀ p a,(child T parent digit p a).card≤1)
    (C : Finset D) (color : I→I→D) (S : Finset I) (sites : S=insert v (insert u T))
    (cover : ∀x∈S,∀y∈S,y≠x→color x y∈C→related parent digit δ x y)
    (abundant : ∀d∈C,S.card<pairCount S color d) : C.card≤1 := by
  classical
  have h := triple_bound T parent digit δ nz u v hu hv same cap
  rw [←sites] at h
  have high (d : D) (hd : d∈C) : 2*(S.card+1)≤(ordered S color d).card := by
    have p := abundant d hd
    unfold pairCount at p
    omega
  have total := (sum_le_sum high).trans ((family_bound S C color parent digit δ cover).trans h)
  have upper : C.card*(2*(S.card+1))≤2*(S.card+2) := by simpa using total
  have positive : 0<S.card := card_pos.mpr ⟨v,by simp [sites]⟩
  by_contra! bad
  have lower := Nat.mul_le_mul_right (2*(S.card+1)) (show 2≤C.card by omega)
  omega


/-- A unique three-site child and singleton remaining children imply the
two-deletion hypothesis of the exceptional counting theorem. -/
theorem choose_representatives (S : Finset I) (parent : I→P) (digit : I→k) (p₀ : P) (a₀ : k)
    (triple : (child S parent digit p₀ a₀).card=3)
    (rest : ∀ p a,(p≠p₀ ∨ a≠a₀)→(child S parent digit p a).card≤1) :
    ∃ T : Finset I, ∃u v : I, u∉T ∧ v∉insert u T ∧ digit u=digit v ∧
      S=insert v (insert u T) ∧ ∀ p a,(child T parent digit p a).card≤1 := by
  classical
  obtain ⟨u,v,w,uv,uw,vw,h⟩ := card_eq_three.mp triple
  have um : u∈child S parent digit p₀ a₀ := by rw [h]; simp
  have vm : v∈child S parent digit p₀ a₀ := by rw [h]; simp
  obtain ⟨us,up,ud⟩ := mem_filter.mp um
  obtain ⟨vs,vp,vd⟩ := mem_filter.mp vm
  let T := (S.erase u).erase v
  have siteEq : S=insert v (insert u T) := by
    ext x
    by_cases xu : x=u
    · subst x; simp [us]
    by_cases xv : x=v
    · subst x; simp [vs]
    simp [T,xu,xv]
  refine ⟨T,u,v,by simp [T],by simp [T,uv.symm],ud.trans vd.symm,siteEq,?_⟩
  intro p a
  have sub : child T parent digit p a⊆child S parent digit p a := by
    intro x hx
    obtain ⟨mx,px,dx⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨(mem_erase.mp (mem_erase.mp mx).2).2,px,dx⟩
  by_cases par : p=p₀
  · by_cases hue : a=a₀
    · subst p; subst a
      apply le_trans (card_le_card (t:={w}) ?_) (by simp)
      intro x hx
      have inOld := sub hx
      rw [h,mem_insert,mem_insert,mem_singleton] at inOld
      have m := (mem_filter.mp hx).1
      have xv := (mem_erase.mp m).1
      have xu := (mem_erase.mp (mem_erase.mp m).2).1
      exact mem_singleton.mpr ((inOld.resolve_left xu).resolve_left xv)
    · exact (card_le_card sub).trans (rest p a (.inr hue))
  · exact (card_le_card sub).trans (rest p a (.inl par))

theorem unique_triple_monochrome (S : Finset I) (parent : I→P) (digit : I→k) (p₀ : P) (a₀ δ : k)
    (nz : δ≠0) (triple : (child S parent digit p₀ a₀).card=3)
    (rest : ∀p a,(p≠p₀ ∨ a≠a₀)→(child S parent digit p a).card≤1)
    (C : Finset D) (color : I→I→D)
    (cover : ∀x∈S,∀y∈S,y≠x→color x y∈C→related parent digit δ x y)
    (abundant : ∀d∈C,S.card<pairCount S color d) : C.card≤1 := by
  obtain ⟨T,u,v,hu,hv,same,sites,cap⟩ := choose_representatives S parent digit p₀ a₀ triple rest
  exact triple_monochrome T parent digit δ nz u v hu hv same cap C color S sites cover abundant

end Erdos132.SignedTripleCapacity
#print axioms Erdos132.SignedTripleCapacity.triple_bound
#print axioms Erdos132.SignedTripleCapacity.triple_monochrome
#print axioms Erdos132.SignedTripleCapacity.unique_triple_monochrome
