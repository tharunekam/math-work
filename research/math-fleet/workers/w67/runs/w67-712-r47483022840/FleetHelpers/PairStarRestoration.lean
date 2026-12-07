import FormalConjecturesForMathlib.Combinatorics.Hypergraph.Finite
import Mathlib

namespace FleetHelpers.PairStarRestoration
open Finset
variable {V : Type*} [DecidableEq V]

def coedges (F : Finset (Finset V)) (a b : V) := F.filter (fun T => a∈T ∧ b∈T)
def stripped (F : Finset (Finset V)) (a b : V) := F.filter (fun T => ¬(a∈T ∧ b∈T))
def missing (F : Finset (Finset V)) (a b : V) := ∀ T∈F, a∈T → b∉T
def triple (a b x : V) : Finset V := {a,b,x}
def star (a b : V) (W : Finset V) := W.image (triple a b)
def restore (F : Finset (Finset V)) (a b : V) (W : Finset V) := F ∪ star a b W
def independentCommon (F : Finset (Finset V)) (a b : V) (W : Finset V) :=
  ∀ x∈W, ∀ y∈W, x≠y → triple a x y∉F ∨ triple b x y∉F

theorem stripCard (F : Finset (Finset V)) (a b : V) :
    (coedges F a b).card+(stripped F a b).card=F.card :=
  Finset.card_filter_add_card_filter_not (s:=F) (fun T => a∈T ∧ b∈T)

theorem stripMissing (F : Finset (Finset V)) (a b : V) : missing (stripped F a b) a b := by
  intro T hT ha hb
  exact (mem_filter.mp hT).2 ⟨ha,hb⟩

theorem stripSafe (F : Finset (Finset V)) (a b : V) (safe : ¬F.ContainsCompleteHypergraph 3 4) :
    ¬(stripped F a b).ContainsCompleteHypergraph 3 4 := by
  rintro ⟨Q,hQ,sub⟩
  exact safe ⟨Q,hQ,fun _ hx => (mem_filter.mp (sub hx)).1⟩

theorem stripUniform (F : Finset (Finset V)) (a b : V) (u : F.IsUniform 3) :
    (stripped F a b).IsUniform 3 := fun _ he => u _ (mem_filter.mp he).1

theorem capPlusCodegree (Z : Nat) (cap : ∀ (K : Finset (Finset V)) (a b : V),a≠b →
    K.IsUniform 3 → ¬K.ContainsCompleteHypergraph 3 4 → missing K a b → K.card≤Z)
    (F : Finset (Finset V)) (u : F.IsUniform 3) (safe : ¬F.ContainsCompleteHypergraph 3 4)
    (a b : V) (ab : a≠b) : F.card≤Z+(coedges F a b).card := by
  have hi := cap (stripped F a b) a b ab (stripUniform F a b u) (stripSafe F a b safe) (stripMissing F a b)
  have split := stripCard F a b
  omega

private theorem coordinateOfStar {a b x : V} {W : Finset V} (xa : x≠a) (xb : x≠b)
    (hit : triple a b x∈star a b W) : x∈W := by
  obtain ⟨w,hw,eq⟩ := mem_image.mp hit
  have member : x∈triple a b w := eq.symm ▸ (by simp [triple] : x∈triple a b x)
  have same : x=w := by simpa [triple,xa,xb] using member
  exact same.symm ▸ hw

theorem restoreCard (F : Finset (Finset V)) (a b : V) (W : Finset V)
    (no : missing F a b) (outside : ∀ x∈W,x≠a ∧ x≠b) :
    (restore F a b W).card=F.card+W.card := by
  have disj : Disjoint F (star a b W) := by
    apply Finset.disjoint_left.mpr
    intro T h1 h2
    obtain ⟨x,_,rfl⟩ := mem_image.mp h2
    exact no _ h1 (by simp [triple]) (by simp [triple])
  have inject : Set.InjOn (triple a b) W := by
    intro x hx y _ eq
    have belongs : x∈triple a b y := eq ▸ (by simp [triple] : x∈triple a b x)
    simpa [triple,(outside x hx).1,(outside x hx).2] using belongs
  rw [restore,card_union_of_disjoint disj,star,card_image_of_injOn inject]

theorem restoreUniform (F : Finset (Finset V)) (a b : V) (W : Finset V)
    (ab : a≠b) (outside : ∀ x∈W,x≠a ∧ x≠b) (u : F.IsUniform 3) :
    (restore F a b W).IsUniform 3 := by
  intro T hT
  rcases mem_union.mp hT with old|new
  · exact u _ old
  · obtain ⟨x,hx,rfl⟩ := mem_image.mp new
    simp [triple,ab,Ne.symm (outside x hx).1,Ne.symm (outside x hx).2]

private theorem oldOfAbsent (F : Finset (Finset V)) (a b : V) (W : Finset V) {T : Finset V}
    (h : T∈restore F a b W) (off : a∉T ∨ b∉T) : T∈F := by
  rcases mem_union.mp h with old|new
  · exact old
  · obtain ⟨w,_,rfl⟩ := mem_image.mp new
    rcases off with aoff|boff
    · exact (aoff (by simp [triple])).elim
    · exact (boff (by simp [triple])).elim

theorem restoreSafe (F : Finset (Finset V)) (a b : V) (W : Finset V) (ab : a≠b)
    (no : missing F a b) (safe : ¬F.ContainsCompleteHypergraph 3 4)
    (ind : independentCommon F a b W) : ¬(restore F a b W).ContainsCompleteHypergraph 3 4 := by
  classical
  rintro ⟨Q,q4,all⟩
  have present (k : V) (isk : k=a ∨ k=b) : k∈Q := by
    by_contra absent
    apply safe
    refine ⟨Q,q4,?_⟩
    intro T ht
    have kt : k∉T := fun hk => absent ((mem_powersetCard.mp ht).1 hk)
    apply oldOfAbsent F a b W (all ht)
    rcases isk with rfl|rfl
    · exact Or.inl kt
    · exact Or.inr kt
  have ha := present a (Or.inl rfl)
  have hb := present b (Or.inr rfl)
  let R := (Q.erase a).erase b
  have hb' : b∈Q.erase a := mem_erase.mpr ⟨Ne.symm ab,hb⟩
  have two : R.card=2 := by
    rw [show R=(Q.erase a).erase b from rfl,card_erase_of_mem hb',card_erase_of_mem ha,q4]
  obtain ⟨x,y,xy,e⟩ := card_eq_two.mp two
  have rm (t : V) (inside : t∈R) : t∈Q ∧ t≠a ∧ t≠b :=
    ⟨(mem_erase.mp (mem_erase.mp inside).2).2,(mem_erase.mp (mem_erase.mp inside).2).1,(mem_erase.mp inside).1⟩
  have X := rm x (by rw [e]; simp)
  have Y := rm y (by rw [e]; simp)
  have face (i j k : V) (ci : i∈Q) (cj : j∈Q) (ck : k∈Q)
      (ij : i≠j) (ik : i≠k) (jk : j≠k) : triple i j k∈restore F a b W := by
    apply all
    apply mem_powersetCard.mpr
    exact ⟨by intro v hv; simp only [triple,mem_insert,mem_singleton] at hv
              rcases hv with rfl|rfl|rfl <;> assumption,by simp [triple,ij,ik,jk]⟩
  have owner (z : V) (h : z∈Q ∧ z≠a ∧ z≠b) : z∈W := by
    have T := face a b z ha hb h.1 ab (Ne.symm h.2.1) (Ne.symm h.2.2)
    rcases mem_union.mp T with old|new
    · exact (no _ old (by simp [triple]) (by simp [triple])).elim
    · exact coordinateOfStar h.2.1 h.2.2 new
  have left := face a x y ha X.1 Y.1 (Ne.symm X.2.1) (Ne.symm Y.2.1) xy
  have right := face b x y hb X.1 Y.1 (Ne.symm X.2.2) (Ne.symm Y.2.2) xy
  have oldL : triple a x y∈F := oldOfAbsent F a b W left (Or.inr (by simp [triple,Ne.symm ab,Ne.symm X.2.2,Ne.symm Y.2.2]))
  have oldR : triple b x y∈F := oldOfAbsent F a b W right (Or.inl (by simp [triple,ab,Ne.symm X.2.1,Ne.symm Y.2.1]))
  rcases ind x (owner x X) y (owner y Y) xy with hl|hr
  · exact hl oldL
  · exact hr oldR

theorem independentOfSafe (F : Finset (Finset V)) (a b : V) (W : Finset V) (ab : a≠b)
    (outside : ∀ x∈W,x≠a ∧ x≠b) (safe : ¬(restore F a b W).ContainsCompleteHypergraph 3 4) :
    independentCommon F a b W := by
  classical
  intro x hx y hy xy
  by_contra! both
  have X := outside x hx
  have Y := outside y hy
  let Q : Finset V := {a,b,x,y}
  have size : Q.card=4 := by simp [Q,ab,Ne.symm X.1,Ne.symm Y.1,Ne.symm X.2,Ne.symm Y.2,xy]
  apply safe
  refine ⟨Q,size,?_⟩
  intro T ht
  obtain ⟨sub,three⟩ := mem_powersetCard.mp ht
  have omitted : ∃ z∈Q,z∉T := by
    by_contra! all
    have n := card_le_card all
    omega
  obtain ⟨z,hz,absent⟩ := omitted
  have included : T⊆Q.erase z := fun t hh => mem_erase.mpr ⟨fun eq => absent (eq ▸ hh),sub hh⟩
  have form : T=Q.erase z := eq_of_subset_of_card_le included (by rw [card_erase_of_mem hz,size,three])
  rw [form]
  have choices : z=a ∨ z=b ∨ z=x ∨ z=y := by simpa [Q] using hz
  rcases choices with e|e|e|e <;> subst z
  · have eq : Q.erase a=triple b x y := by
      ext v
      simp only [Q,triple,mem_erase,mem_insert,mem_singleton]
      grind
    exact eq.symm ▸ mem_union_left _ both.2
  · have eq : Q.erase b=triple a x y := by
      ext v
      simp only [Q,triple,mem_erase,mem_insert,mem_singleton]
      grind
    exact eq.symm ▸ mem_union_left _ both.1
  · have eq : Q.erase x=triple a b y := by
      ext v
      simp only [Q,triple,mem_erase,mem_insert,mem_singleton]
      grind
    exact eq.symm ▸ mem_union_right F (mem_image.mpr ⟨y,hy,rfl⟩)
  · have eq : Q.erase y=triple a b x := by
      ext v
      simp only [Q,triple,mem_erase,mem_insert,mem_singleton]
      grind
    exact eq.symm ▸ mem_union_right F (mem_image.mpr ⟨x,hx,rfl⟩)

theorem restoreCriterion (F : Finset (Finset V)) (a b : V) (W : Finset V) (ab : a≠b)
    (outside : ∀ x∈W,x≠a ∧ x≠b) (no : missing F a b) (safe : ¬F.ContainsCompleteHypergraph 3 4) :
    ¬(restore F a b W).ContainsCompleteHypergraph 3 4 ↔ independentCommon F a b W :=
  ⟨independentOfSafe F a b W ab outside,restoreSafe F a b W ab no safe⟩

theorem singletonSafe (F : Finset (Finset V)) (a b x : V) (ab : a≠b)
    (no : missing F a b) (safe : ¬F.ContainsCompleteHypergraph 3 4) :
    ¬(restore F a b {x}).ContainsCompleteHypergraph 3 4 := by
  apply restoreSafe F a b _ ab no safe
  intro u hu v hv uv
  simp only [mem_singleton] at hu hv
  exact (uv (hu.trans hv.symm)).elim

#print axioms stripCard
#print axioms capPlusCodegree
#print axioms restoreCard
#print axioms restoreUniform
#print axioms restoreSafe
#print axioms restoreCriterion
#print axioms singletonSafe
end FleetHelpers.PairStarRestoration
