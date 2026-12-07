import RareEdgeDeletion
import DoubleMatchingSelection

namespace Erdos132.MatchingEndpoints
open Finset Erdos132.RareEdgeDeletion Erdos132.DoubleMatchingSelection

variable {α : Type*} [DecidableEq α]

private theorem mem_support_iff {F : Finset (α×α)} {x : α} :
    x∈support F ↔ ∃ e∈F, x=e.1 ∨ x=e.2 := by
  constructor
  · intro h
    rcases mem_union.mp h with a|b
    · obtain ⟨e,he,ev⟩ := mem_image.mp a
      exact ⟨e,he,Or.inl ev.symm⟩
    · obtain ⟨e,he,ev⟩ := mem_image.mp b
      exact ⟨e,he,Or.inr ev.symm⟩
  · rintro ⟨e,he,h|h⟩
    · exact mem_union_left _ (mem_image.mpr ⟨e,he,h.symm⟩)
    · exact mem_union_right _ (mem_image.mpr ⟨e,he,h.symm⟩)

theorem matching_support (F : Finset (α×α)) (simple : ∀e∈F,e.1≠e.2)
    (disjoint : ¬Adjacent F) : (support F).card=2*F.card := by
  classical
  induction F using Finset.induction_on with
  | empty => simp [support]
  | @insert e F absent ih =>
    have distinct := simple e (mem_insert_self _ _)
    have smaller : ¬Adjacent F := by
      rintro ⟨a,ha,b,hb,ne,x,xa,xb⟩
      exact disjoint ⟨a,mem_insert_of_mem ha,b,mem_insert_of_mem hb,ne,x,xa,xb⟩
    have count := ih (fun q hq => simple q (mem_insert_of_mem hq)) smaller
    have outer (u : α) (ep : u=e.1 ∨ u=e.2) : u∉support F := by
      intro h
      obtain ⟨f,hf,other⟩ := mem_support_iff.mp h
      have ne : e≠f := fun eq => absent (eq.symm ▸ hf)
      exact disjoint ⟨e,mem_insert_self _ _,f,mem_insert_of_mem hf,ne,u,ep,other⟩
    have one := outer e.1 (Or.inl rfl)
    have two := outer e.2 (Or.inr rfl)
    have union : support (insert e F)=insert e.1 (insert e.2 (support F)) := by
      ext x
      simp only [support,image_insert,mem_union,mem_insert]
      tauto
    rw [union,card_insert_of_notMem (by simpa [distinct] using one),
      card_insert_of_notMem two,card_insert_of_notMem absent,count]
    omega

/-- Each colour has six distinct endpoints. Among nine sites the two sets
therefore have three common endpoints from which to choose incidences. -/
theorem three_common (U : Finset α) (R B : Finset (α×α)) (size : U.card=9)
    (rsize : R.card=3) (bsize : B.card=3)
    (sr : ∀e∈R,e.1≠e.2) (sb : ∀e∈B,e.1≠e.2)
    (red : ¬Adjacent R) (blue : ¬Adjacent B)
    (rs : support R⊆U) (bs : support B⊆U) :
    ∃x∈support R∩support B,∃y∈support R∩support B,∃z∈support R∩support B,
      x≠y ∧ x≠z ∧ y≠z := by
  apply two_lt_card.mp
  have r := matching_support R sr red
  have b := matching_support B sb blue
  have total := card_union_add_card_inter (support R) (support B)
  have sub : support R∪support B⊆U := union_subset rs bs
  have bound := card_le_card sub
  omega

private theorem at_most_two {x y z : α} (xy : x≠y) (xz : x≠z) (yz : y≠z)
    (e : α×α) (h : endpoint x e) (j : endpoint y e) (k : endpoint z e) : False := by
  rcases h with h|h <;> rcases j with j|j <;> rcases k with k|k <;> grind

/-- The disjointness hypothesis here excludes coincident unoriented pairs
between the two distance classes. -/
theorem independent_common (U : Finset α) (R B : Finset (α×α)) (size : U.card=9)
    (rsize : R.card=3) (bsize : B.card=3)
    (sr : ∀e∈R,e.1≠e.2) (sb : ∀e∈B,e.1≠e.2)
    (red : ¬Adjacent R) (blue : ¬Adjacent B)
    (rs : support R⊆U) (bs : support B⊆U)
    (separate : ∀r∈R,∀b∈B,∀x y : α,x≠y →
      endpoint x r → endpoint y r → endpoint x b → endpoint y b → False) :
    ∃r∈R,∃r'∈R,r≠r' ∧ ∃b∈B,∃b'∈B,b≠b' ∧
      ∃x y : α, endpoint x r ∧ endpoint x b ∧ endpoint y r' ∧ endpoint y b' := by
  obtain ⟨x,hx,y,hy,z,hz,xy,xz,yz⟩ := three_common U R B size rsize bsize sr sb red blue rs bs
  obtain ⟨r₀,hr₀,rx⟩ := mem_support_iff.mp (mem_inter.mp hx).1
  obtain ⟨r₁,hr₁,ry⟩ := mem_support_iff.mp (mem_inter.mp hy).1
  obtain ⟨r₂,hr₂,rz⟩ := mem_support_iff.mp (mem_inter.mp hz).1
  obtain ⟨b₀,hb₀,bx⟩ := mem_support_iff.mp (mem_inter.mp hx).2
  obtain ⟨b₁,hb₁,byy⟩ := mem_support_iff.mp (mem_inter.mp hy).2
  obtain ⟨b₂,hb₂,bz⟩ := mem_support_iff.mp (mem_inter.mp hz).2
  have diff : r₀=r₁ → b₀≠b₁ := by
    intro rr bb
    exact separate r₀ hr₀ b₀ hb₀ x y xy rx (rr.symm ▸ ry) bx (bb.symm ▸ byy)
  have noRed : ¬(r₀=r₁ ∧ r₁=r₂) := by
    rintro ⟨u,v⟩
    exact at_most_two xy xz yz r₀ rx (u.symm ▸ ry) ((u.trans v).symm ▸ rz)
  have noBlue : ¬(b₀=b₁ ∧ b₁=b₂) := by
    rintro ⟨u,v⟩
    exact at_most_two xy xz yz b₀ bx (u.symm ▸ byy) ((u.trans v).symm ▸ bz)
  rcases two_independent r₀ r₁ r₂ b₀ b₁ b₂ diff noRed noBlue with
    ⟨rr,bb⟩|⟨rr,bb⟩|⟨rr,bb⟩
  · exact ⟨_,hr₀,_,hr₁,rr,_,hb₀,_,hb₁,bb,x,y,rx,bx,ry,byy⟩
  · exact ⟨_,hr₀,_,hr₂,rr,_,hb₀,_,hb₂,bb,x,z,rx,bx,rz,bz⟩
  · exact ⟨_,hr₁,_,hr₂,rr,_,hb₁,_,hb₂,bb,y,z,ry,byy,rz,bz⟩

/-- Three selected endpoints hit the whole red matching and at least two
blue edges. Each selected red endpoint has its distinct red partner among
the six surviving sites. -/
theorem six_old (U : Finset α) (R B : Finset (α×α)) (size : U.card=9)
    (rsize : R.card=3) (bsize : B.card=3)
    (sr : ∀e∈R,e.1≠e.2) (sb : ∀e∈B,e.1≠e.2)
    (red : ¬Adjacent R) (blue : ¬Adjacent B)
    (rs : support R⊆U) (bs : support B⊆U)
    (separate : ∀r∈R,∀b∈B,∀x y : α,x≠y →
      endpoint x r → endpoint y r → endpoint x b → endpoint y b → False) :
    ∃ D ⊆ U, D.card=3 ∧ (U\D).card=6 ∧
      (∀e∈R,(e.1∈D ∧ e.2∈U\D) ∨ (e.2∈D ∧ e.1∈U\D)) ∧
      (B.filter fun e => e.1∈U\D ∧ e.2∈U\D).card≤1 := by
  classical
  obtain ⟨r,hr,r',hr',rr,b,hb,b',hb',bb,x,y,rx,bx,ry,byy⟩ :=
    independent_common U R B size rsize bsize sr sb red blue rs bs separate
  let pick := fun e : α×α => if e=r then x else if e=r' then y else e.1
  let D := R.image pick
  have pp (e : α×α) (he : e∈R) : endpoint (pick e) e := by
    by_cases a : e=r
    · subst e
      simpa only [pick,if_pos rfl] using rx
    by_cases a' : e=r'
    · subst e
      simpa [pick,rr.symm] using ry
    · exact Or.inl (by simp [pick,a,a'])
  have sub : D⊆U := by
    intro z hz
    obtain ⟨e,he,rfl⟩ := mem_image.mp hz
    exact rs (mem_support_iff.mpr ⟨e,he,pp e he⟩)
  have vals {e f : α×α} (a : e∈R) (b : f∈R)
      (z : α) (p : endpoint z e) (q : endpoint z f) : e=f := by
    by_contra ne
    exact red ⟨e,a,f,b,ne,z,p,q⟩
  have inj : Set.InjOn pick (R : Set (α×α)) := by
    intro e he f hf same
    exact vals he hf _ (pp e he) (same.symm ▸ pp f hf)
  have count : D.card=3 := (card_image_of_injOn inj).trans rsize
  have old : (U\D).card=6 := by rw [card_sdiff_of_subset sub,size,count]
  have unique {e : α×α} (he : e∈R) (z : α) (inside : z∈D) (ep : endpoint z e) :
      z=pick e := by
    obtain ⟨f,hf,eq⟩ := mem_image.mp inside
    have same : f=e := vals hf he z (eq ▸ pp f hf) ep
    simpa only [same] using eq.symm
  have xD : x∈D := by
    have v := mem_image_of_mem pick hr
    simpa [pick] using v
  have yD : y∈D := by
    have v := mem_image_of_mem pick hr'
    simpa [pick,rr.symm] using v
  let oldBlue := B.filter fun e => e.1∈U\D ∧ e.2∈U\D
  have missing {z : α} {e : α×α} (zd : z∈D) (ep : endpoint z e) : e∉oldBlue := by
    intro present
    obtain ⟨_,p,q⟩ := mem_filter.mp present
    rcases ep with eq|eq
    · exact (mem_sdiff.mp p).2 (eq ▸ zd)
    · exact (mem_sdiff.mp q).2 (eq ▸ zd)
  have smaller : oldBlue ⊆ (B.erase b).erase b' := by
    intro e he
    have ne : e≠b := fun eq => missing xD bx (eq ▸ he)
    have ne' : e≠b' := fun eq => missing yD byy (eq ▸ he)
    exact mem_erase.mpr ⟨ne',mem_erase.mpr ⟨ne,(mem_filter.mp he).1⟩⟩
  refine ⟨D,sub,count,old,?_,?_⟩
  · intro e he
    have first : e.1∈U := rs (mem_support_iff.mpr ⟨e,he,Or.inl rfl⟩)
    have last : e.2∈U := rs (mem_support_iff.mpr ⟨e,he,Or.inr rfl⟩)
    have member : pick e∈D := mem_image_of_mem pick he
    rcases pp e he with h|h
    · exact Or.inl ⟨h ▸ member,mem_sdiff.mpr ⟨last,fun hit =>
        sr e he (h.symm.trans (unique he _ hit (Or.inr rfl)).symm)⟩⟩
    · exact Or.inr ⟨h ▸ member,mem_sdiff.mpr ⟨first,fun hit =>
        sr e he ((unique he _ hit (Or.inl rfl)).trans h)⟩⟩
  · have v := card_le_card smaller
    rw [card_erase_of_mem (mem_erase.mpr ⟨bb.symm,hb'⟩),card_erase_of_mem hb,bsize] at v
    exact v

end Erdos132.MatchingEndpoints
#print axioms Erdos132.MatchingEndpoints.matching_support
#print axioms Erdos132.MatchingEndpoints.three_common
#print axioms Erdos132.MatchingEndpoints.independent_common
#print axioms Erdos132.MatchingEndpoints.six_old
